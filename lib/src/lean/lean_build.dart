// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:async';
import 'dart:collection';
import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';
import 'package:path/path.dart' as p;

import '../diagnostics/diagnostic.dart';
import '../diagnostics/diagnostic_codes.dart';
import '../ir/ir_decl.dart';
import '../ir/ir_term.dart';
import '../process/compiled_scripts.dart';
import '../process/lean_launcher.dart';
import '../proof/proof_planner.dart';
import '../source/source_file.dart';
import 'certificate_export.dart';
import 'lean_codegen.dart';
import 'lean_driver.dart';
import 'lean_messages.dart';
import 'lean_names.dart';
import 'lean_project.dart';
import 'prooflang_search_source.dart';
import 'source_map.dart';
import 'toolchain.dart';
import 'verification.dart';

final class LeanBuildOptions {
  /// Where the Lake project is written (`generated/lean`).
  final String outputDir;

  /// An existing workspace's `.lake/packages` with a built Mathlib at the
  /// pinned revision (see [LeanProjectWriter]).
  final String? sharedPackages;

  /// False: generate the project only (`export-lean`), do not run Lean.
  final bool runLean;
  final Duration timeout;
  final int parallelism;
  final List<String> extraImports;

  /// Also export a proof certificate for the verified obligations
  /// (`generated/certificate/`), which `verify --offline` checks with
  /// ProofLang's kernel, without Lean.
  final bool certify;

  /// Read the search scripts from this file instead of the project's own
  /// store, and never write them: `verify --offline` regenerates with the
  /// scripts the certified build used.
  final String? searchScriptsFrom;

  /// `--explain` (since 0.37.0): a Lean error in a claim's portfolio lists
  /// the alternatives Lean tried there.
  final bool explain;

  /// `--incremental` (since 0.67.0): a theorem an earlier build verified,
  /// whose key is unchanged, is not proved again (`_IncrementalCache`).
  /// Ignored with [certify], whose certificate needs every proof.
  final bool incremental;

  /// Starts every Lean process of the build (`--nice`, since 0.150.0). Never
  /// part of what the build's cache compares: it changes no result.
  final LeanLauncher launcher;

  /// Where the certificate's exporter is kept compiled, if anywhere (since
  /// 0.161.0). Like [launcher], it changes no result.
  final CompiledScripts? compiledScripts;

  const LeanBuildOptions({
    required this.outputDir,
    this.sharedPackages,
    this.runLean = true,
    this.timeout = const Duration(minutes: 10),
    this.parallelism = 4,
    this.extraImports = const [],
    this.certify = false,
    this.searchScriptsFrom,
    this.explain = false,
    this.incremental = false,
    this.launcher = const LeanLauncher(),
    this.compiledScripts,
  });
}

final class LeanBuildResult {
  final List<LeanModuleOutput> outputs;
  final List<VerificationRecord> records;
  final List<Diagnostic> diagnostics;

  /// Modules whose Lean result came from the cache rather than a run.
  final int reused;
  final int compiled;

  /// With [LeanBuildOptions.certify]: how many obligations the exported
  /// certificate covers, or why exporting failed.
  final int? certified;
  final String? certificateError;

  /// The search scripts code generation replayed (what a certificate of
  /// [outputs] must ship).
  final Map<String, String> scriptsUsed;

  LeanBuildResult({
    required this.outputs,
    required this.records,
    required this.diagnostics,
    this.reused = 0,
    this.compiled = 0,
    this.certified,
    this.certificateError,
    this.scriptsUsed = const {},
  });
}

/// Generates Lean for [modules] (in dependency order), writes the Lake
/// project, and — unless [LeanBuildOptions.runLean] is false — compiles
/// every module and applies the verification rules.
///
/// [sources] maps each module name to its ProofLang file (for positions).
Future<LeanBuildResult> buildLean({
  required List<IrModule> modules,
  required Map<String, SourceFile> sources,
  required IrTerm? Function(ConstRef ref) typeOf,
  required IrStructure? Function(ConstRef ref) structureOf,
  required IrExtern? Function(ConstRef ref) externOf,
  // As [LeanCodegen.unfoldingOf]: externs' unfoldings alone when not given.
  IrTerm? Function(ConstRef ref)? unfoldingOf,
  required LeanBuildOptions options,
}) async {
  final searchCache = options.searchScriptsFrom != null
      ? _SearchScriptCache.loadFile(options.searchScriptsFrom!)
      : _SearchScriptCache.load(options.outputDir);
  // What code generation replays (the store grows during the build).
  final scriptsUsed = Map<String, String>.of(searchCache.scripts);
  // Every module's Lean, with [stubs] written as axioms: a fresh planner
  // and generator each time, as generation records what it writes.
  (LeanCodegen, List<LeanModuleOutput>) generate(Set<ConstRef> stubs) {
    final codegen = LeanCodegen(
      typeOf: typeOf,
      structureOf: structureOf,
      externOf: externOf,
      unfoldingOf: unfoldingOf,
      planner: ProofPlanner(),
      extraImports: options.extraImports,
      knownSearchScripts: searchCache.scripts,
      stubbedTheorems: stubs,
    );
    return (
      codegen,
      [
        for (final m in modules)
          codegen.generate(m, sourcePath: sources[m.name]!.uri),
      ],
    );
  }

  var (codegen, outputs) = generate(const {});
  // `--incremental` (since 0.67.0): a theorem an earlier build verified,
  // with the same key now (nothing it depends on changed), is written as
  // an axiom and keeps its record. Keys come from the full generation, the
  // one an earlier build verified. Never with a certificate, which needs
  // every proof.
  final incremental = options.incremental && options.runLean && !options.certify
      ? _IncrementalCache.load(options.outputDir)
      : null;
  final theoremKeys = incremental == null
      ? const <ConstRef, String>{}
      : _theoremKeys(modules, outputs);
  final reusedRecords = <ConstRef, VerificationRecord>{
    if (incremental != null)
      for (final MapEntry(key: theorem, value: key) in theoremKeys.entries)
        theorem: ?incremental.verified(LeanNames.declaration(theorem), key),
  };
  // A mutual group (since 0.70.0) is reused whole or not at all: its
  // block is one Lean declaration group, stubbed only as a whole.
  final mutualGroups = _mutualTheoremGroups(modules);
  reusedRecords.removeWhere(
    (theorem, _) =>
        mutualGroups[theorem]?.any((m) => !reusedRecords.containsKey(m)) ??
        false,
  );
  if (reusedRecords.isNotEmpty) {
    (codegen, outputs) = generate(reusedRecords.keys.toSet());
  }
  // The search tactic's module, compiled first (its dependents wait on it
  // like on any import) but never verified: it holds no ProofLang
  // declarations.
  final support =
      outputs.any((o) => o.generatedImports.contains(LeanNames.searchModule))
      ? _searchSupportOutput()
      : null;
  final allOutputs = [?support, ...outputs];
  LeanProjectWriter(
    options.outputDir,
    sharedPackages: options.sharedPackages,
  ).write(allOutputs);

  final diagnostics = <Diagnostic>[...codegen.diagnostics];
  if (!options.runLean) {
    return LeanBuildResult(
      outputs: outputs,
      records: const [],
      diagnostics: diagnostics,
      scriptsUsed: scriptsUsed,
    );
  }

  final declaredAxioms = {
    for (final m in modules)
      for (final d in m.decls)
        if (d is IrAxiom) LeanNames.declaration(d.ref),
  };
  final driver = LeanDriver(
    options.outputDir,
    timeout: options.timeout,
    launcher: options.launcher,
  );
  final cache = _BuildCache.load(options.outputDir);
  final pool = _Pool(options.parallelism);
  final keys = <String, String>{};
  final futures = <String, Future<ModuleCompileResult>>{};
  var reused = 0;
  var compiled = 0;

  for (final out in allOutputs) {
    // The key covers the module's text, the keys of what it imports (so a
    // change anywhere upstream invalidates it) and the toolchain identity.
    final key = sha256
        .convert(
          utf8.encode(
            [
              LeanToolchain.identity,
              out.text,
              for (final i in out.generatedImports) keys[i] ?? '',
            ].join('\u0000'),
          ),
        )
        .toString();
    keys[out.leanModule] = key;
    final importsDone = [
      for (final i in out.generatedImports)
        if (futures[i] case final f?) f.then((r) => (i, r)),
    ];
    futures[out.leanModule] = () async {
      for (final (name, r) in await Future.wait(importsDone)) {
        if (!r.producedOlean) {
          return ModuleCompileResult(
            messages: const [],
            exitCode: -1,
            failedImport: name,
          );
        }
      }
      final cached = cache.lookup(out.leanModule, key);
      if (cached != null &&
          (!cached.producedOlean ||
              File(driver.oleanPathOf(out)).existsSync())) {
        reused++;
        return cached;
      }
      final r = await pool.run(() => driver.compile(out));
      compiled++;
      cache.store(out.leanModule, key, r);
      return r;
    }();
  }

  // The support module has no ProofLang source, so it is never verified:
  // if it fails, say why at each module that uses it (they themselves only
  // report a failed import).
  if (support != null) {
    try {
      final r = await futures[support.leanModule]!;
      if (!r.producedOlean) {
        final error = r.messages.where((m) => m.isError).firstOrNull;
        final why = error == null
            ? (r.timedOut ? 'Lean timed out' : 'exit code ${r.exitCode}')
            : 'line ${error.line}: ${error.text.trim().split('\n').first}';
        for (final out in outputs) {
          if (!out.generatedImports.contains(support.leanModule)) continue;
          diagnostics.add(
            Diagnostic(
              LeanCodes.leanError,
              sources[out.proofLangModule]!.span(0, 0),
              "Lean: the 'strategy search' support module failed to compile "
              '($why)',
            ),
          );
        }
      }
    } on LeanSetupError {
      // Reported for each module below.
    }
  }

  // A stubbed theorem, by Lean name → the axioms it was verified with: a
  // theorem citing it is checked against those ([verifyModule]).
  final stubbedAxioms = {
    for (final MapEntry(:key, :value) in reusedRecords.entries)
      LeanNames.declaration(key): value.axioms,
  };
  final records = <VerificationRecord>[];
  for (var i = 0; i < outputs.length; i++) {
    final out = outputs[i];
    final ModuleCompileResult result;
    try {
      result = await futures[out.leanModule]!;
    } on LeanSetupError catch (e) {
      diagnostics.add(
        Diagnostic(
          LeanCodes.toolchainUnavailable,
          sources[out.proofLangModule]!.span(0, 0),
          e.message,
        ),
      );
      continue;
    }
    final v = verifyModule(
      out,
      result,
      source: sources[out.proofLangModule]!,
      declaredAxioms: declaredAxioms,
      explain: options.explain,
      stubbedAxioms: stubbedAxioms,
    );
    // The module's reused records, in declaration order with the rest. They
    // stand only if Lean ran the whole module (compiled, no error outside a
    // declaration, its end marker reported): otherwise its stubs may not
    // even have been read, and they fail as the others do, rather than
    // stand on an earlier build (and their entries go).
    final reusedHere = [
      for (final o in modules[i].obligations)
        if (o.origin case TheoremOrigin(:final theorem)
            when reusedRecords.containsKey(theorem))
          v.ranToEnd
              ? _asReused(reusedRecords[theorem]!, o.id)
              : VerificationRecord(
                  obligationId: o.id,
                  declaration: theorem.qualified,
                  leanName: LeanNames.declaration(theorem),
                  status: VerificationStatus.failed,
                  reason: 'not checked: Lean did not run the whole module',
                ),
    ];
    records.addAll(
      _inObligationOrder(modules[i], [...v.records, ...reusedHere]),
    );
    diagnostics.addAll(v.diagnostics);
    searchCache.addAll(v.foundScripts);
  }
  cache.save();
  searchCache.save();
  // Verdicts are kept at the keys of the text Lean compiled (never at a
  // generation no build compiled: a searched theorem's next generation
  // replays the script found, text whose verdict only Lean can give).
  incremental?.update(theoremKeys, records);
  int? certified;
  String? certificateError;
  if (options.certify) {
    try {
      certified = await exportCertificate(
        projectDir: options.outputDir,
        leanPath: await driver.leanPath(),
        launcher: options.launcher,
        compiled: options.compiledScripts,
        outputs: outputs,
        records: records,
        scriptsUsed: scriptsUsed,
        // A mutual group links offline all at once: every member is
        // exported, whichever the verified theorems mention.
        alsoExport: [
          for (final m in modules)
            for (final d in m.decls)
              if (d is IrDefinition && d.mutual) LeanNames.declaration(d.ref),
        ],
      );
    } on CertificateExportError catch (e) {
      certificateError = e.message;
    } on LeanSetupError catch (e) {
      certificateError = e.message;
    }
  }
  return LeanBuildResult(
    outputs: outputs,
    records: records,
    diagnostics: diagnostics,
    reused: reused,
    compiled: compiled,
    scriptsUsed: scriptsUsed,
    certified: certified,
    certificateError: certificateError,
  );
}

/// The `prooflang_search` support module. Its source is embedded
/// ([proofLangSearchSource]), so this works in a compiled executable too.
LeanModuleOutput _searchSupportOutput() {
  return LeanModuleOutput(
    proofLangModule: '',
    leanModule: LeanNames.searchModule,
    path: LeanNames.searchModuleFile,
    text: proofLangSearchSource,
    sourceMap: LeanSourceMap(const []),
    audits: const [],
    generatedImports: const [],
  );
}

/// Scripts `strategy search` found, by obligation id (the semantic hash of
/// the sequent), in `<project>/.prooflang-search.json`. Unlike the build
/// cache, an entry survives edits to the module: the same goal anywhere
/// replays its script first ([LeanCodegen.knownSearchScripts]), and the
/// search runs again only if the replay fails. Scripts are only hints —
/// Lean checks the replay like any proof — so a stale entry costs time,
/// never soundness. Entries from another toolchain are discarded.
final class _SearchScriptCache {
  static const _version = 1;

  final String path;

  /// Obligation id → found script; never shrinks within a build (a
  /// replayed script logs nothing, and must stay stored).
  final Map<String, String> scripts;
  bool _changed = false;

  _SearchScriptCache(this.path, this.scripts);

  factory _SearchScriptCache.load(String dir) =>
      _SearchScriptCache.loadFile(p.join(dir, '.prooflang-search.json'));

  /// From [path]; a missing or unreadable file is an empty store.
  factory _SearchScriptCache.loadFile(String path) {
    final file = File(path);
    try {
      final j = jsonDecode(file.readAsStringSync()) as Map<String, Object?>;
      if (j['version'] == _version &&
          j['toolchain'] == LeanToolchain.identity) {
        // Copied eagerly (not a lazy `cast` view), so a malformed entry
        // fails here, inside the `try`, and the cache starts empty.
        return _SearchScriptCache(
          file.path,
          Map<String, String>.from(j['scripts'] as Map),
        );
      }
    } on Object {
      // Missing or unreadable: start empty.
    }
    return _SearchScriptCache(file.path, {});
  }

  void addAll(Map<String, String> found) {
    for (final MapEntry(:key, :value) in found.entries) {
      if (scripts[key] != value) {
        scripts[key] = value;
        _changed = true;
      }
    }
  }

  void save() {
    if (!_changed) return;
    final file = File(path);
    file.parent.createSync(recursive: true);
    // Sorted, so the file is stable across builds.
    final sorted = Map.fromEntries(
      scripts.entries.toList()..sort((a, b) => a.key.compareTo(b.key)),
    );
    file.writeAsStringSync(
      const JsonEncoder.withIndent('  ').convert({
        'version': _version,
        'toolchain': LeanToolchain.identity,
        'scripts': sorted,
      }),
    );
  }
}

/// Lean results by module and content key, in `<project>/.prooflang-build.json`.
/// A hit means "this exact text, against these exact dependencies and this
/// toolchain, was already checked" — so the messages (and hence the
/// verdict) are reproduced without running Lean again.
final class _BuildCache {
  static const _version = 1;

  final String path;
  final Map<String, Object?> _entries;

  _BuildCache(this.path, this._entries);

  factory _BuildCache.load(String dir) {
    final file = File(p.join(dir, '.prooflang-build.json'));
    try {
      final j = jsonDecode(file.readAsStringSync()) as Map<String, Object?>;
      if (j['version'] == _version) {
        return _BuildCache(file.path, (j['modules'] as Map).cast());
      }
    } on Object {
      // Missing or unreadable: start empty.
    }
    return _BuildCache(file.path, {});
  }

  ModuleCompileResult? lookup(String module, String key) {
    final e = _entries[module];
    if (e is! Map || e['key'] != key) return null;
    return ModuleCompileResult(
      messages: [
        for (final m in e['messages'] as List)
          LeanMessage.fromJson((m as Map).cast()),
      ],
      exitCode: e['exitCode'] as int,
    );
  }

  void store(String module, String key, ModuleCompileResult r) {
    // A timeout says nothing about the module; never cache it.
    if (r.timedOut) {
      _entries.remove(module);
      return;
    }
    _entries[module] = {
      'key': key,
      'exitCode': r.exitCode,
      'messages': [for (final m in r.messages) m.toJson()],
    };
  }

  void save() {
    final sorted = SplayTreeMap<String, Object?>.of(_entries);
    File(path).writeAsStringSync(
      '${const JsonEncoder.withIndent('  ').convert({'version': _version, 'modules': sorted})}\n',
    );
  }
}

/// The key of each theorem `--incremental` may reuse (since 0.67.0; since
/// 0.70.0 a mutual one too, its group keyed as one), from the full generation
/// [outputs] of [modules] (in dependency order): a SHA-256 over
/// - its module's *base key*: the toolchain identity, the module's
///   generated Lean with each theorem's lines replaced by a placeholder
///   line and without the audit (its definitions, structures, instances,
///   externs, the generator's version line, and where each theorem is),
///   every theorem's semantic hash in the module in declaration order (its
///   statement: what a proof citing it sees), and the base keys of the
///   modules it imports;
/// - its own generated lines (its statement and its proof; a mutual
///   group's, every member's);
/// - and the keys of the earlier theorems (of its module, or of an earlier
///   one) its lines mention by name: a theorem it may cite, whose proof
///   (and so whose axioms, or failure) is then part of its own verdict.
///   Over-approximated (a local variable named like a theorem counts too),
///   never under: Lean's tactics use a theorem of the project only when
///   its name is written.
///
/// So editing a proof changes that theorem's key and those of the
/// theorems citing it; a statement, every key in its module and
/// downstream; anything else in a module, or moving a theorem, the same.
///
/// [buildLean] calls it on the full generation (no stubs: the text an
/// earlier build verified), to choose which theorems to stub and to key
/// [_IncrementalCache.update].
Map<ConstRef, String> _theoremKeys(
  List<IrModule> modules,
  List<LeanModuleOutput> outputs,
) {
  String digest(List<String> parts) =>
      sha256.convert(utf8.encode(parts.join('\u0000'))).toString();
  final baseKeys = <String, String>{};
  // Every theorem's key (since 0.70.0 a mutual group's members share one).
  final keys = <ConstRef, String>{};
  // The theorems keyed so far (earlier ones), by the names a proof may
  // write: the Lean name's last component and the full Lean name, unquoted.
  final earlier = <(String, String, ConstRef)>[];
  for (var i = 0; i < modules.length; i++) {
    final module = modules[i];
    final output = outputs[i];
    final theorems = [
      for (final d in module.decls)
        if (d is IrTheorem) d,
    ];
    final byLeanName = {
      for (final t in theorems) LeanNames.declaration(t.ref): t,
    };
    // Each theorem's lines (1-based, inclusive), from its declaration
    // region in the source map.
    final regions = <String, (int, int)>{};
    for (final e in output.sourceMap.entries) {
      final name = e.declaration;
      if (e.kind != SourceMapKind.declaration || name == null) continue;
      if (!byLeanName.containsKey(name)) continue;
      final (start, end) = regions[name] ?? (e.leanStartLine, e.leanEndLine);
      regions[name] = (
        e.leanStartLine < start ? e.leanStartLine : start,
        e.leanEndLine > end ? e.leanEndLine : end,
      );
    }
    final lines = output.text.split('\n');
    // The theorem each line belongs to (null: none).
    final theoremAt = List<String?>.filled(lines.length, null);
    for (final MapEntry(key: name, value: (start, end)) in regions.entries) {
      for (var l = start; l <= end && l <= lines.length; l++) {
        theoremAt[l - 1] = name;
      }
    }
    final base = [
      for (var l = 0; l < lines.length; l++)
        if (theoremAt[l] case final name?)
          // One placeholder per theorem, where it is.
          if (l == 0 || theoremAt[l - 1] != name) '⟨theorem $name⟩' else null
        else if (!lines[l].startsWith('#print axioms'))
          lines[l],
    ].nonNulls.join('\n');
    final baseKey = digest([
      LeanToolchain.identity,
      base,
      for (final t in theorems) module.hashes[t.ref] ?? '',
      for (final imported in module.imports) baseKeys[imported] ?? '',
    ]);
    baseKeys[module.name] = baseKey;
    // [t]'s generated lines, or null when it has none.
    String? textOf(IrTheorem t) {
      final region = regions[LeanNames.declaration(t.ref)];
      if (region == null) return null;
      final (start, end) = region;
      return lines
          .sublist(start - 1, end.clamp(start - 1, lines.length))
          .join('\n');
    }

    for (final t in theorems) {
      if (keys.containsKey(t.ref)) continue;
      // A mutual group (since 0.70.0) is keyed as one: Lean checks its
      // block as one, and its members cite each other. Its key covers
      // every member's lines, and is each member's.
      final group = t.mutualGroup == null
          ? [t]
          : [
              for (final x in theorems)
                if (x.mutualGroup == t.mutualGroup) x,
            ];
      final texts = [for (final x in group) textOf(x)];
      if (texts.contains(null)) continue;
      final text = texts.join('\n');
      // The names written: whole tokens, and their dotted components. With
      // no quotes, as in [earlier] (since 0.134.0): a proof may cite
      // `theorem «lemma»` as `M.lemma` or `M.«lemma»`.
      final tokens = <String>{
        for (final token
            in text
                .replaceAll(RegExp('[«»]'), '')
                .split(RegExp(r"[\s()\[\]{},;:⟨⟩@!←→=+*\-<>]+")))
          if (token.isNotEmpty) ...[token, ...token.split('.')],
      };
      final key = digest([
        baseKey,
        text,
        for (final (short, full, ref) in earlier)
          if (tokens.contains(short) || tokens.contains(full)) keys[ref]!,
      ]);
      for (final x in group) {
        keys[x.ref] = key;
        earlier.add((x.ref.name, LeanNames.inEnvironment(x.ref), x.ref));
      }
    }
  }
  return keys;
}

/// The members of each mutual theorem group of [modules] (since 0.70.0),
/// by member: `--incremental` reuses a group whole or not at all, as its
/// `mutual … end` block is one ([buildLean]).
Map<ConstRef, List<ConstRef>> _mutualTheoremGroups(List<IrModule> modules) {
  final groups = <ConstRef, List<ConstRef>>{};
  for (final module in modules) {
    final byGroup = <int, List<ConstRef>>{};
    for (final d in module.decls) {
      if (d case IrTheorem(:final mutualGroup?)) {
        (byGroup[mutualGroup] ??= []).add(d.ref);
      }
    }
    for (final members in byGroup.values) {
      for (final m in members) {
        groups[m] = members;
      }
    }
  }
  return groups;
}

/// [record] (an earlier build's) as this build's record of obligation
/// [obligationId], marked [VerificationRecord.reused]. For [buildLean].
VerificationRecord _asReused(VerificationRecord record, String obligationId) =>
    VerificationRecord(
      obligationId: obligationId,
      declaration: record.declaration,
      leanName: record.leanName,
      status: record.status,
      axioms: record.axioms,
      toolchain: record.toolchain,
      searchScripts: record.searchScripts,
      reused: true,
    );

/// [records] of [module] in its obligations' order (a record of no known
/// obligation last), as a build without reused records lists them. For
/// [buildLean].
List<VerificationRecord> _inObligationOrder(
  IrModule module,
  List<VerificationRecord> records,
) {
  final position = {for (final (i, o) in module.obligations.indexed) o.id: i};
  int at(VerificationRecord r) =>
      position[r.obligationId] ?? module.obligations.length;
  return [...records]..sort((a, b) => at(a).compareTo(at(b)));
}

/// The theorems earlier `--incremental` builds verified (since 0.67.0),
/// in `generated/lean/.prooflang-incremental.json`: by Lean name, the key
/// it was verified at ([_theoremKeys]) and its record. A theorem whose key
/// is the same now is not proved again; one that failed, or whose module
/// was built and no longer has it verified, has no entry. Entries of
/// modules not built or not checked this time stay (their keys decide
/// when they are).
///
/// A `strategy search` theorem is proved once more after it is first
/// verified: its key is from a generation without the script the search
/// found, and the next generation replays that script (other lines, so
/// another key), which Lean must check (a script may not replay: it may
/// not even parse back). From then on it is reused like any other.
final class _IncrementalCache {
  static const _version = 1;

  final String path;

  /// Lean name → `{key, record}` (the record's JSON): what earlier builds
  /// verified, read from [path] once and written back by [update], so a
  /// build reuses a theorem without proving it.
  final Map<String, Object?> _theoremEntriesCache;

  _IncrementalCache(this.path, this._theoremEntriesCache);

  factory _IncrementalCache.load(String dir) {
    final file = File(p.join(dir, '.prooflang-incremental.json'));
    try {
      final j = jsonDecode(file.readAsStringSync()) as Map<String, Object?>;
      if (j['version'] == _version) {
        return _IncrementalCache(file.path, (j['theorems'] as Map).cast());
      }
    } on Object {
      // Missing or unreadable: nothing is reused.
    }
    return _IncrementalCache(file.path, {});
  }

  /// The record theorem [leanName] was verified with at [key], or null
  /// (another key, no entry, or not verified).
  VerificationRecord? verified(String leanName, String key) {
    final e = _theoremEntriesCache[leanName];
    if (e is! Map || e['key'] != key) return null;
    try {
      final record = VerificationRecord.fromJson((e['record'] as Map).cast());
      return record.status == VerificationStatus.verified ? record : null;
    } on Object {
      return null;
    }
  }

  /// Records this build's verdict on every theorem of [keys] it has one
  /// on: the verified ones (reused included) at their key, the others
  /// removed. A theorem with no record (its module never checked: Lean
  /// could not be set up for it) keeps its entry. Then saves.
  void update(Map<ConstRef, String> keys, List<VerificationRecord> records) {
    final byLeanName = {for (final r in records) r.leanName: r};
    for (final MapEntry(key: theorem, value: key) in keys.entries) {
      final leanName = LeanNames.declaration(theorem);
      final r = byLeanName[leanName];
      if (r == null) continue;
      if (r.status != VerificationStatus.verified) {
        _theoremEntriesCache.remove(leanName);
        continue;
      }
      final stored = r.toJson()..remove('reused');
      _theoremEntriesCache[leanName] = {'key': key, 'record': stored};
    }
    final sorted = SplayTreeMap<String, Object?>.of(_theoremEntriesCache);
    File(path).writeAsStringSync(
      '${const JsonEncoder.withIndent('  ').convert({'version': _version, 'theorems': sorted})}\n',
    );
  }
}

/// Limits how many Lean processes run at once.
final class _Pool {
  final int size;
  int _running = 0;
  final Queue<Completer<void>> _waiting = Queue();

  _Pool(this.size);

  Future<T> run<T>(Future<T> Function() task) async {
    if (_running >= size) {
      final c = Completer<void>();
      _waiting.add(c);
      await c.future;
    }
    _running++;
    try {
      return await task();
    } finally {
      _running--;
      if (_waiting.isNotEmpty) _waiting.removeFirst().complete();
    }
  }
}
