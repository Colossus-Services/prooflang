// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:meta/meta.dart';

import '../diagnostics/diagnostic.dart';
import '../diagnostics/diagnostic_codes.dart';
import '../ir/ir_decl.dart';
import '../proof/proof_planner.dart';
import '../source/source_file.dart';
import 'lean_codegen.dart';
import 'lean_messages.dart';
import 'toolchain.dart';

enum VerificationStatus {
  /// Compiled, audited, and depends only on allowed axioms.
  verified,

  /// A proof was given but Lean rejected it, or it is incomplete or uses an
  /// undeclared axiom.
  failed,

  /// No proof was given (`sorry` was generated on purpose).
  open,
}

/// Who checked a record's proof.
enum Checker {
  /// Lean's kernel, during `build` / `verify`.
  lean,

  /// ProofLang's own kernel (`lib/src/kernel/`), re-checking a certificate
  /// during `verify --offline`, without Lean.
  prooflangKernel,
}

/// How an offline record's certified theorem is tied to the ProofLang
/// statement it claims to prove.
enum StatementLink {
  /// The certificate's statement, converted back to ProofLang, has the
  /// theorem's semantic hash: checked, nothing trusted.
  hash,

  /// The statement could not be converted back, so it is trusted to be
  /// Lean's elaboration of the generated source (whose text hash matches).
  source,
}

/// The verdict for one obligation (`doc/lean_backend.md` §5). Records are
/// created by exactly two rules — [verifyModule] (Lean) and the offline
/// verifier (`lib/src/verify/offline_verify.dart`, ProofLang's kernel) —
/// and [VerificationStatus.verified] has no other source.
@immutable
final class VerificationRecord {
  final String obligationId;

  /// The ProofLang declaration: `Module.theorem` or `Module.Instance.law`.
  final String declaration;
  final String leanName;
  final VerificationStatus status;

  /// Axioms the proof depends on, as Lean reports them (empty if unknown).
  final List<String> axioms;

  /// Why the status is not `verified`.
  final String? reason;
  final String toolchain;

  /// For `strategy search`: the tactic scripts the searches found, in proof
  /// order (one per `search` step, e.g. per `have` claim). An author can
  /// paste each as `by:` to skip that search next time.
  final List<String> searchScripts;

  final Checker checker;

  /// For [Checker.prooflangKernel]: how the statement was linked.
  final StatementLink? link;

  /// Verified by an earlier build and not checked again (`verify
  /// --incremental`, since 0.67.0): nothing it depends on changed since
  /// (its key, `lean_build.dart`'s `_IncrementalCache`).
  final bool reused;

  VerificationRecord({
    required this.obligationId,
    required this.declaration,
    required this.leanName,
    required this.status,
    List<String> axioms = const [],
    this.reason,
    String? toolchain,
    List<String> searchScripts = const [],
    this.checker = Checker.lean,
    this.link,
    this.reused = false,
  }) : searchScripts = List.unmodifiable(searchScripts),
       axioms = List.unmodifiable(axioms),
       toolchain = toolchain ?? LeanToolchain.identity;

  /// User-declared ProofLang axioms this verdict assumes.
  List<String> get assumedAxioms => [
    for (final a in axioms)
      if (!LeanToolchain.allowedAxioms.contains(a)) a,
  ];

  Map<String, Object?> toJson() => {
    'declaration': declaration,
    'obligation': obligationId,
    'lean': leanName,
    'status': status.name,
    'axioms': axioms,
    'reason': ?reason,
    if (searchScripts.isNotEmpty) 'search': searchScripts,
    'toolchain': toolchain,
    // Only when not Lean, so Lean records keep their format.
    if (checker != Checker.lean) 'checker': checker.name,
    'link': ?link?.name,
    // Only when set, so other records keep their format.
    if (reused) 'reused': true,
  };

  static VerificationRecord fromJson(Map<String, Object?> j) =>
      VerificationRecord(
        obligationId: j['obligation'] as String,
        declaration: j['declaration'] as String,
        leanName: j['lean'] as String,
        status: VerificationStatus.values.byName(j['status'] as String),
        axioms: [for (final a in j['axioms'] as List) a as String],
        reason: j['reason'] as String?,
        toolchain: j['toolchain'] as String,
        checker: switch (j['checker']) {
          final String c => Checker.values.byName(c),
          _ => Checker.lean,
        },
        link: switch (j['link']) {
          final String l => StatementLink.values.byName(l),
          _ => null,
        },
        reused: j['reused'] == true,
      );
}

/// What running Lean on one module produced.
@immutable
final class ModuleCompileResult {
  final List<LeanMessage> messages;
  final int exitCode;
  final bool timedOut;

  /// Set when the module was not run because a module it imports failed.
  final String? failedImport;

  ModuleCompileResult({
    required List<LeanMessage> messages,
    required this.exitCode,
    this.timedOut = false,
    this.failedImport,
  }) : messages = List.unmodifiable(messages);

  /// Lean wrote the module's `.olean` (it does so only without errors), so
  /// modules importing it can be compiled.
  bool get producedOlean => exitCode == 0 && !timedOut && failedImport == null;
}

@immutable
final class ModuleVerification {
  final List<VerificationRecord> records;
  final List<Diagnostic> diagnostics;

  /// Obligation id → the script `prooflang_search` found for it in this
  /// run (from keyed found-messages), for the build's search cache.
  final Map<String, String> foundScripts;

  /// Whether Lean ran the whole module (since 0.67.0): it compiled, had no
  /// error outside an audited declaration, and reported its end marker
  /// ([moduleEndMarker], written when theorems are stubbed). What an
  /// earlier build verified stands only then (`--incremental`): otherwise
  /// the module's stubs may not even have been read.
  final bool ranToEnd;

  ModuleVerification(
    List<VerificationRecord> records,
    List<Diagnostic> diagnostics, {
    Map<String, String> foundScripts = const {},
    this.ranToEnd = false,
  }) : records = List.unmodifiable(records),
       diagnostics = List.unmodifiable(diagnostics),
       foundScripts = Map.unmodifiable(foundScripts);
}

/// `ProofLang search found (<key>): <script>`, the key optional (older
/// support modules and hand-written calls have none).
final _searchFound = RegExp(r'^ProofLang search found(?: \(([^)]*)\))?: ');

/// The `strategy automatic` portfolio a Lean error at [line] (1-based) is
/// on, when it is on one of its alternatives (a `| (intros; t; done)`
/// line): its alternatives in order, each with its line, and the index of
/// the one at [line]. Null when [line] is no alternative's (an error in a
/// `by:` block, or on a claim's own `have` line). Any portfolio: a claim's,
/// a claim's own closing step's, a theorem's. For [verifyModule] (since
/// 0.37.0).
({List<(int, String)> alternatives, int at})? _portfolioAt(
  LeanModuleOutput module,
  int line,
) {
  final lines = module.text.split('\n');
  if (line < 1 || line > lines.length) return null;
  int indent(String l) => l.length - l.trimLeft().length;
  bool isAlternative(String l) => l.trimLeft().startsWith('| (intros; ');
  final here = lines[line - 1];
  if (!isAlternative(here)) return null;
  final level = indent(here);
  // Up to the portfolio's `first`, two columns left of its alternatives.
  var header = line - 2;
  while (header >= 0 &&
      !(lines[header].trim() == 'first' &&
          indent(lines[header]) == level - 2)) {
    if (lines[header].trim().isNotEmpty && indent(lines[header]) < level) {
      return null;
    }
    header--;
  }
  if (header < 0) return null;
  final alternatives = <(int, String)>[];
  for (var i = header + 1; i < lines.length; i++) {
    final l = lines[i];
    if (l.trim().isEmpty) continue;
    if (indent(l) < level) break;
    if (indent(l) != level || !isAlternative(l)) continue;
    var alt = l.trimLeft().substring(2).trim();
    // `(intros; t; done)`: the tactic `t` itself.
    if (alt.startsWith('(intros; ') && alt.endsWith('; done)')) {
      alt = alt.substring('(intros; '.length, alt.length - '; done)'.length);
    }
    alternatives.add((i + 1, alt));
  }
  final at = alternatives.indexWhere((a) => a.$1 == line);
  return at < 0 ? null : (alternatives: alternatives, at: at);
}

/// A Lean error's first line [text], said as what it means on a
/// [portfolio]'s alternative: `strategy automatic` did not close the goal.
/// Lean's `first` reports the last alternative's error when all fail; an
/// earlier one's when it escaped `first` (a heartbeat timeout), which then
/// stopped the portfolio. Without a portfolio, [text] unchanged. For
/// [verifyModule] (since 0.37.0).
String _portfolioMessage(
  ({List<(int, String)> alternatives, int at})? portfolio,
  String text,
) {
  if (portfolio == null) return text;
  final (alternatives, at) = (portfolio.alternatives, portfolio.at);
  final tactic = alternatives[at].$2;
  if (at == alternatives.length - 1) {
    return '`strategy automatic` did not close it '
        '(${alternatives.length} alternatives; the last, `$tactic`: $text)';
  }
  return '`strategy automatic` did not close it: `$tactic` '
      '(alternative ${at + 1} of ${alternatives.length}) stopped it: $text';
}

/// Applies the verification rules to one compiled module:
///
/// An obligation is **verified** iff
/// 1. no Lean error falls inside its generated lines, and the module has no
///    error outside any declaration (e.g. an import);
/// 2. the audit reports its axioms, and they do not include `sorryAx`;
/// 3. its axioms ⊆ {propext, Classical.choice, Quot.sound} ∪
///    [declaredAxioms] (axioms written as ProofLang `axiom`s).
///
/// Lean messages become diagnostics at ProofLang positions through the
/// source map: errors `PL5001`, warnings `PL5002`; audit failures `PL6xxx`.
/// Since 0.37.0 an error in a claim is named by it, and with [explain] an
/// error on a `strategy automatic` portfolio lists the alternatives Lean
/// tried (up to the one reported) as hints.
///
/// [stubbedAxioms] (since 0.67.0, `verify --incremental`): the theorems an
/// earlier build verified, generated as axioms of their statements this
/// time (by Lean name), each with the axioms it was verified with. A
/// theorem citing one reports the stub among its axioms; it stands for
/// those, so the rules apply to them instead.
ModuleVerification verifyModule(
  LeanModuleOutput module,
  ModuleCompileResult result, {
  required SourceFile source,
  required Set<String> declaredAxioms,
  bool explain = false,
  Map<String, List<String>> stubbedAxioms = const {},
}) {
  final diagnostics = <Diagnostic>[];
  final moduleSpan = source.span(0, 0);

  String declarationOf(AuditTarget a) => switch (a.obligation.origin) {
    TheoremOrigin(:final theorem) => theorem.qualified,
    InstanceLawOrigin(:final instance, :final law) =>
      '${instance.qualified}.$law',
  };

  /// Lean name → the scripts `prooflang_search` reported finding, in
  /// message (hence source) order.
  final searchScripts = <String, List<String>>{};

  /// Obligation id → found script, from keyed messages.
  final foundScripts = <String, String>{};

  VerificationRecord record(
    AuditTarget a,
    VerificationStatus status, {
    List<String> axioms = const [],
    String? reason,
  }) => VerificationRecord(
    obligationId: a.obligation.id,
    declaration: declarationOf(a),
    leanName: a.leanName,
    status: status,
    axioms: axioms,
    reason: reason,
    searchScripts: searchScripts[a.leanName] ?? const [],
  );

  // A module that could not run at all fails every obligation in it.
  final whole = switch (result) {
    ModuleCompileResult(:final failedImport?) => (
      LeanCodes.importFailed,
      "not checked: imported module '$failedImport' failed to compile",
    ),
    ModuleCompileResult(timedOut: true) => (
      LeanCodes.timeout,
      'Lean did not finish within the time limit',
    ),
    _ => null,
  };
  if (whole != null) {
    diagnostics.add(Diagnostic(whole.$1, moduleSpan, whole.$2));
    return ModuleVerification([
      for (final a in module.audits)
        record(a, VerificationStatus.failed, reason: whole.$2),
    ], diagnostics);
  }

  final auditedNames = {for (final a in module.audits) a.leanName};
  final axiomsOf = <String, List<String>>{};
  final errorsOf = <String, List<LeanMessage>>{};
  final moduleErrors = <LeanMessage>[];
  for (final m in result.messages) {
    if (m.isInfo) {
      final report = parseAxiomReport(m.text);
      if (report != null) axiomsOf[report.$1] = report.$2;
      final decl = module.sourceMap.declarationAt(m.line);
      final found = _searchFound.firstMatch(m.text);
      if (found != null && decl != null) {
        final script = m.text.substring(found.end).trim();
        (searchScripts[decl] ??= []).add(script);
        if (found.group(1) case final key? when key.isNotEmpty) {
          foundScripts[key] = script;
        }
        diagnostics.add(
          Diagnostic(
            ProofCodes.searchFound,
            module.sourceMap.map(m.line, m.column) ?? moduleSpan,
            'search found: $script',
            hints: ['to skip the search next time, write `by: $script`'],
          ),
        );
      }
      continue;
    }
    // `hasSorry` duplicates what the audit reports as `sorryAx`; the audit
    // is the authority, with a clearer PL6001.
    if (m.kind == 'hasSorry') continue;
    final span = module.sourceMap.map(m.line, m.column) ?? moduleSpan;
    final lines = m.text.trim().split('\n');
    // The claim the error is in (since 0.37.0), and with `--explain` what
    // its `strategy automatic` tried there.
    final claim = m.isError ? module.sourceMap.claimAt(m.line) : null;
    final portfolio = m.isError ? _portfolioAt(module, m.line) : null;
    final message = _portfolioMessage(portfolio, lines.first);
    diagnostics.add(
      Diagnostic(
        m.isError ? LeanCodes.leanError : LeanCodes.leanWarning,
        span,
        claim?.label == null
            ? 'Lean: $message'
            : 'Lean, at ${claim!.label}: $message',
        hints: [
          if (lines.length > 1 && lines.skip(1).join('\n').trim().isNotEmpty)
            lines.skip(1).join('\n').trim(),
          // The alternatives Lean ran: up to the one reported.
          if (explain && portfolio != null)
            for (final (_, a) in portfolio.alternatives.take(portfolio.at + 1))
              'tried: $a',
        ],
      ),
    );
    if (m.isError) {
      // An error inside an audited declaration (a theorem or law) fails
      // that obligation. Any other error — outside every declaration, or in
      // a definition, structure, instance or extern check — fails the whole
      // module: those declarations have no audit of their own, and an
      // extern whose declared type Lean rejects would otherwise leave
      // theorems that use it "verified" under a wrong ProofLang reading.
      final decl = module.sourceMap.declarationAt(m.line);
      if (decl != null && auditedNames.contains(decl)) {
        (errorsOf[decl] ??= []).add(m);
      } else {
        moduleErrors.add(m);
      }
    }
  }

  final records = <VerificationRecord>[];
  for (final a in module.audits) {
    final span = a.obligation.span ?? moduleSpan;
    final errors = [...?errorsOf[a.leanName], ...moduleErrors];
    // A stub's axioms are those it was verified with (in order, once each).
    final axioms = switch (axiomsOf[a.leanName]) {
      final reported? => {
        for (final ax in reported) ...(stubbedAxioms[ax] ?? [ax]),
      }.toList(),
      null => null,
    };
    if (errors.isNotEmpty) {
      final first = errors.first;
      final claim = module.sourceMap.claimAt(first.line);
      final message = _portfolioMessage(
        _portfolioAt(module, first.line),
        first.text.trim().split('\n').first,
      );
      records.add(
        record(
          a,
          VerificationStatus.failed,
          axioms: axioms ?? const [],
          reason: claim?.label == null
              ? 'Lean: $message'
              : 'Lean, at ${claim!.label}: $message',
        ),
      );
      continue;
    }
    if (axioms == null) {
      const reason = 'the axiom audit did not report on this declaration';
      diagnostics.add(Diagnostic(KernelCodes.missingAudit, span, reason));
      records.add(record(a, VerificationStatus.failed, reason: reason));
      continue;
    }
    if (axioms.contains('sorryAx')) {
      if (a.plan is SorryPlan) {
        records.add(
          record(
            a,
            VerificationStatus.open,
            axioms: axioms,
            reason: 'no proof',
          ),
        );
      } else {
        const reason = 'the proof is incomplete: it uses sorry';
        diagnostics.add(Diagnostic(KernelCodes.usesSorry, span, reason));
        records.add(
          record(a, VerificationStatus.failed, axioms: axioms, reason: reason),
        );
      }
      continue;
    }
    final undeclared = [
      for (final ax in axioms)
        if (!LeanToolchain.allowedAxioms.contains(ax) &&
            !declaredAxioms.contains(ax))
          ax,
    ];
    if (undeclared.isNotEmpty) {
      final reason = 'depends on undeclared axioms: ${undeclared.join(', ')}';
      diagnostics.add(Diagnostic(KernelCodes.undeclaredAxiom, span, reason));
      records.add(
        record(a, VerificationStatus.failed, axioms: axioms, reason: reason),
      );
      continue;
    }
    records.add(record(a, VerificationStatus.verified, axioms: axioms));
  }
  return ModuleVerification(
    records,
    diagnostics,
    foundScripts: foundScripts,
    ranToEnd:
        moduleErrors.isEmpty &&
        result.messages.any(
          (m) => m.isInfo && m.text.contains(moduleEndMarker),
        ),
  );
}
