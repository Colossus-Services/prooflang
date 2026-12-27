// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';
import 'dart:isolate';

import 'package:path/path.dart' as p;

import '../importer/lean_export.dart';
import '../importer/lean_to_ir.dart';
import '../ir/ir_canonical.dart';
import '../ir/ir_decl.dart';
import '../ir/ir_ops.dart' as ir;
import '../ir/ir_printer.dart';
import '../ir/ir_term.dart';
import '../kernel/kernel_certificate.dart';
import '../kernel/kernel_digest.dart';
import '../kernel/kernel_env.dart';
import '../kernel/kernel_pins.dart';
import '../kernel/kernel_expr.dart' as k;
import '../kernel/kernel_level.dart';
import '../kernel/kernel_name.dart';
import '../lean/certificate_export.dart';
import '../lean/lean_codegen.dart';
import '../lean/lean_names.dart';
import '../lean/toolchain.dart';
import '../lean/verification.dart';
import '../kernel/kernel_check.dart';
import '../native/native_elaborator.dart';
import '../native/native_externs.dart';
import '../native/native_linking.dart';
import '../std/prelude.dart';

/// The outcome of `verify --offline`: one record per obligation, and notes
/// about the certificate as a whole.
final class OfflineVerification {
  final List<VerificationRecord> records;
  final List<String> notes;

  OfflineVerification(this.records, this.notes);
}

/// Verifies the obligations of [outputs] (the Lean a build *would*
/// generate for [modules] — regenerated here, no Lean is run) against the
/// certificate in [dir], with ProofLang's own kernel.
///
/// An obligation is **verified** iff
/// 1. the certificate was made from exactly this generated module (its
///    text hash matches the manifest) for exactly this obligation id;
/// 2. the kernel accepts the whole certificate, down to `Init` (nothing in
///    it is trusted);
/// 3. its theorem is in the certificate, and depends only on Lean's
///    standard axioms and the project's declared ones;
/// 4. its statement *means* the ProofLang theorem ([StatementLink.hash]):
///    - converted back to ProofLang, it has the theorem's semantic hash;
///    - every declaration that meaning depends on (its meaning closure,
///      `meaningClosure`) is genuine: a library declaration matches its
///      library pin, a project definition converts back to the ProofLang
///      definition's hash, a project axiom to the ProofLang axiom's.
///    A statement that converts to a different meaning, or depends on a
///    library declaration whose content differs from its pin, always
///    fails. One that cannot be fully linked (an instance law; a recursive
///    project definition; an unpinned library declaration) is
///    [StatementLink.source] — it rests on the generated source having been
///    elaborated by Lean — and fails unless [trustElaboration].
///
/// The project's axioms a proof uses must likewise state exactly the
/// ProofLang axioms; Lean's standard ones are fixed by the kernel's pins.
OfflineVerification verifyOffline({
  required List<IrModule> modules,
  required List<LeanModuleOutput> outputs,
  required IrTerm? Function(ConstRef ref) typeOf,
  required String Function(ConstRef ref) identity,
  required String dir,
  bool trustElaboration = false,
  Map<String, String>? libraryPins,
  ir.ProjectionLookup? projectionOf,
}) {
  final notes = <String>[];
  final audits = [
    for (final o in outputs)
      for (final a in o.audits) (o, a),
  ];
  VerificationRecord record(
    AuditTarget a,
    VerificationStatus status, {
    String? reason,
    List<String> axioms = const [],
    StatementLink? link,
  }) => VerificationRecord(
    obligationId: a.obligation.id,
    declaration: _declarationOf(a),
    leanName: a.leanName,
    status: status,
    reason: reason,
    axioms: axioms,
    checker: Checker.prooflangKernel,
    link: link,
  );
  OfflineVerification failAll(String why) => OfflineVerification([
    for (final (_, a) in audits)
      record(a, VerificationStatus.failed, reason: why),
  ], notes);

  // --- the certificate ---
  final manifestFile = File(p.join(dir, manifestFileName));
  final certFile = File(p.join(dir, certificateFile));
  if (!manifestFile.existsSync() || !certFile.existsSync()) {
    return failAll(
      'no certificate: run `prooflang build --certify` (with Lean) first',
    );
  }
  final CertificateManifest manifest;
  try {
    manifest = CertificateManifest.fromJson(
      jsonDecode(manifestFile.readAsStringSync()) as Map<String, Object?>,
    );
  } on Object catch (e) {
    return failAll('unreadable certificate manifest ($e)');
  }
  if (manifest.toolchain != LeanToolchain.identity) {
    notes.add(
      'the certificate was made with ${manifest.toolchain}; this ProofLang '
      'pins ${LeanToolchain.identity}',
    );
  }
  final CheckedCertificate cert;
  final watch = Stopwatch()..start();
  try {
    cert = checkCertificate(certFile.readAsLinesSync());
  } on CertificateError catch (e) {
    return failAll('the ProofLang kernel rejected the certificate: $e');
  }
  notes.add(
    '${cert.env.length} declarations checked by the ProofLang kernel in '
    '${watch.elapsedMilliseconds} ms',
  );

  // --- linking statements back to ProofLang ---
  final known = <String, ConstRef>{};
  final hashes = <ConstRef, String>{};
  final declaredAxioms = <String>{};
  final theorems = <ConstRef, IrTheorem>{};
  for (final m in modules) {
    for (final d in m.decls) {
      if (d is IrTheorem) theorems[d.ref] = d;
      known[LeanNames.inEnvironment(d.ref)] = d.ref;
      if (m.hashes[d.ref] case final h?) hashes[d.ref] = h;
      // Constructors are constants too (`Off.Tree.leaf`).
      if (d is IrInductive) {
        for (final c in d.constructors) {
          final ref = ConstRef(d.ref.module, '${d.ref.name}.${c.name}');
          known[LeanNames.inEnvironment(ref)] = ref;
        }
      }
      // So are a structure's constructor (`S.mk`) and projections (`S.f`).
      if (d is IrStructure) {
        for (final part in [
          'mk',
          for (final f in d.fields) f.name,
          ..._parentFieldNames(d),
        ]) {
          final ref = ConstRef(d.ref.module, '${d.ref.name}.$part');
          known[LeanNames.inEnvironment(ref)] = ref;
        }
      }
      if (d is IrAxiom) declaredAxioms.add(LeanNames.inEnvironment(d.ref));
    }
  }
  // Constants are identified exactly as the elaborator identifies them
  // (its hash, or `unhashed:…` for constructors), so equal statements
  // hash equally.
  final externsByRef = {
    for (final m in modules)
      for (final d in m.decls)
        if (d is IrExtern) d.ref: d,
  };
  final linker = _StatementLinker(
    cert,
    known,
    identity,
    typeOf,
    externOf: (ref) => externsByRef[ref],
    projectionOf: projectionOf,
  );
  // An extern of a polymorphic constant ProofLang knows (since 0.36.0,
  // [polymorphicExterns]: `extern Sup(S: Set(ℝ)) → ℝ = sSup`): the
  // certificate states `@SupSet.sSup ℝ Real.instSupSet S`, which converts
  // back to the extern with exactly those implicit arguments. Only when one
  // extern of the project declares it at that type: with two, a certified
  // term could be either's, and neither is linked (a weak link, not a
  // wrong one).
  final polymorphic = <String, List<IrExtern>>{};
  for (final m in modules) {
    for (final d in m.decls.whereType<IrExtern>()) {
      final known = polymorphicExterns[d.leanName];
      if (d.isClass || known == null || !known.matchesSignature(d)) continue;
      (polymorphic[known.constant] ??= []).add(d);
    }
  }
  for (final MapEntry(key: constant, value: externs) in polymorphic.entries) {
    if (externs.length != 1) continue;
    final known = polymorphicExterns[externs.single.leanName]!;
    // The linker's only, not [known]: the meaning check links what
    // [known] names as project declarations, and `SupSet.sSup` is the
    // library's (pinned).
    linker.externConstants[constant] = externs.single.ref;
    linker.implicitArguments[constant] = known.implicitArguments;
  }
  // A structure's projection functions convert to field accesses, as
  // ProofLang elaborates `p.x`. Not a class's: ProofLang elaborates class
  // fields as constants (`Zero.zero ℕ _`), which `known` links as such.
  for (final m in modules) {
    for (final d in m.decls.whereType<IrStructure>()) {
      if (d.isClass) continue;
      for (final f in d.fields) {
        final ref = ConstRef(d.ref.module, '${d.ref.name}.${f.name}');
        linker.projections[LeanNames.inEnvironment(ref)] = (
          d.ref,
          f.name,
          d.params.length,
        );
      }
      if (d.parents.isEmpty) {
        linker.structureFields[LeanNames.inEnvironment(d.ref)] = (
          d.ref,
          [for (final f in d.fields) f.name],
        );
      }
      for (final name in _parentFieldNames(d)) {
        final ref = ConstRef(d.ref.module, '${d.ref.name}.$name');
        linker.parentProjections[LeanNames.inEnvironment(ref)] = (
          d.ref,
          d.params.length,
        );
      }
    }
  }
  final definitions = {
    for (final m in modules)
      for (final d in m.decls)
        if (d is IrDefinition) LeanNames.inEnvironment(d.ref): d.params.length,
  };
  linker.arityOf = (n) => definitions[n];
  // The project's projection externs, by Lean name (since 0.85.0): the
  // certificate's constants carry no projection marks, so the converter
  // learns them here.
  // Two externs of one Lean constant that disagree link by neither (as
  // the polymorphic externs above): which one a certificate means is not
  // known.
  // An extern of the constant without the clause (or with a constructor
  // not found) disagrees too: its statements hash unreduced.
  final conflicting = <String>{};
  final withoutClause = <String>{};
  for (final e in externsByRef.values) {
    final p = e.projection;
    final ctor = p == null ? null : externsByRef[p.constructor];
    if (p == null || ctor == null) {
      withoutClause.add(e.leanName);
      continue;
    }
    final projection = (
      constructor: ctor.leanName,
      params: p.structureParams(e.params.length),
      field: p.field,
    );
    final earlier = linker.leanProjections[e.leanName];
    if (earlier != null && earlier != projection) {
      conflicting.add(e.leanName);
    }
    linker.leanProjections[e.leanName] = projection;
  }
  conflicting
    ..addAll(withoutClause)
    ..forEach(linker.leanProjections.remove);
  final axiomsCache = <KName, Set<String>>{};
  final pins = libraryPins ?? loadLibraryPins();
  if (pins == null) {
    notes.add(
      'no library pins for ${LeanToolchain.mathlibRev}: library '
      'declarations cannot be checked against Mathlib',
    );
  }
  final meaning = _MeaningChecker(cert, known, pins ?? const {}, linker, {
    for (final m in modules)
      for (final d in m.decls) d.ref: d,
  }, identity);

  final records = <VerificationRecord>[];
  for (final (o, a) in audits) {
    if (manifest.modules[o.leanModule] != moduleTextHash(o.text)) {
      records.add(
        record(
          a,
          VerificationStatus.failed,
          reason:
              'the certificate is for another version of ${o.proofLangModule} '
              '(rebuild with `prooflang build --certify`)',
        ),
      );
      continue;
    }
    if (manifest.obligations[a.leanName] != a.obligation.id) {
      final why = manifest.unproved[a.leanName];
      records.add(
        record(
          a,
          VerificationStatus.failed,
          reason: why != null
              ? 'not proved natively (needs Lean): $why'
              : 'not in the certificate (it was not verified by the build)',
        ),
      );
      continue;
    }
    final decl = cert.env[cert.name(a.leanName)];
    if (decl is! TheoremDecl) {
      records.add(
        record(
          a,
          VerificationStatus.failed,
          reason: 'the certificate has no theorem ${a.leanName}',
        ),
      );
      continue;
    }
    final axioms = _axiomsOf(cert.env, decl.name, axiomsCache).toList()..sort();
    final bad = [
      for (final ax in axioms)
        if (!LeanToolchain.allowedAxioms.contains(ax) &&
            !declaredAxioms.contains(ax))
          ax,
    ];
    if (bad.isNotEmpty) {
      records.add(
        record(
          a,
          VerificationStatus.failed,
          axioms: axioms,
          reason: bad.contains('sorryAx')
              ? 'the proof is incomplete: it uses sorry'
              : 'undeclared axioms: ${bad.join(', ')}',
        ),
      );
      continue;
    }
    // A project axiom the proof uses must state the ProofLang axiom: the
    // certificate could otherwise declare `Off.choice_free : False`.
    final forgedAxiom = [
      for (final ax in axioms)
        if (declaredAxioms.contains(ax) && !meaning.projectLinked(ax)) ax,
    ];
    if (forgedAxiom.isNotEmpty) {
      records.add(
        record(
          a,
          VerificationStatus.failed,
          axioms: axioms,
          reason:
              "the certificate's axiom ${forgedAxiom.join(', ')} does not state "
              'the ProofLang axiom',
        ),
      );
      continue;
    }
    StatementLink link;
    String? weak;
    switch (a.obligation.origin) {
      case TheoremOrigin(:final theorem):
        final r = linker.link(decl, hashes[theorem], theorems[theorem]);
        // A stated instance (`le{x}(a, b)`, since 0.75.0) cannot be told
        // from one search finds in Lean's statement, where every instance
        // is a term: converted back, `a ≤ b` at the only `x` in scope is
        // `a ≤ b`. Not a failure, then, but no link by hash either: by
        // source, as a statement that does not convert back.
        final stated = _statesInstance(theorems[theorem], typeOf);
        if (r == _Link.mismatch && !stated) {
          final ours = theorems[theorem];
          records.add(
            record(
              a,
              VerificationStatus.failed,
              axioms: axioms,
              reason:
                  'the certified theorem states something else than the '
                  'ProofLang theorem (semantic hashes differ): certified '
                  '${linker.lastStatement}, ProofLang '
                  '${ours == null ? '?' : const IrPrinter().sequent(ours.context, ours.statement)}',
            ),
          );
          continue;
        }
        link = r == _Link.hash ? StatementLink.hash : StatementLink.source;
        if (r == _Link.mismatch) {
          weak =
              'the statement states an instance (`f{i}`), which Lean\'s '
              'statement does not tell from one search finds';
        } else if (r != _Link.hash) {
          weak = 'the statement could not be converted back';
        }
      case InstanceLawOrigin(:final instance, :final law):
        // The law's theorem (`NatAddMonoid.associative`) states the law at
        // the instance's fields: linked as a theorem whose statement is
        // the obligation's (the hash of that sequent, as the elaborator
        // hashes a theorem).
        // As the elaborator hashes, a projection at its constructor as its
        // field (since 0.85.0).
        final lawTheorem = IrTheorem(
          ConstRef(instance.module, '${instance.name}.$law'),
          context: a.obligation.context,
          statement: a.obligation.goal,
        );
        final expected = SemanticHasher(
          identity,
          projectionOf: projectionOf,
        ).hashDecl(lawTheorem);
        // Unlike a theorem's, a differing hash is not a hard failure: the
        // law at the instance's fields is ProofLang's own instantiation,
        // which Lean may write in another form (a field given through a
        // definition, a numeral, η/β forms). It stays unlinked, as before
        // 0.12.0: strict mode refuses it, --trust-elaboration accepts it.
        final r = linker.link(decl, expected, lawTheorem);
        link = r == _Link.hash ? StatementLink.hash : StatementLink.source;
        if (r == _Link.mismatch) {
          weak =
              'the certified law converts to another form than the '
              'ProofLang law at this instance: certified '
              '${linker.lastStatement}, ProofLang '
              '${const IrPrinter().sequent(a.obligation.context, a.obligation.goal)}';
        } else if (r != _Link.hash) {
          weak = 'the law could not be converted back';
        }
    }
    // What the statement means rests on its meaning closure being genuine.
    final m = meaning.check(decl);
    if (m.forged != null) {
      records.add(
        record(
          a,
          VerificationStatus.failed,
          axioms: axioms,
          reason:
              "the certificate's ${m.forged} is not Mathlib's (its content "
              'differs from the library pin)',
        ),
      );
      continue;
    }
    if (m.unlinked.isNotEmpty && link == StatementLink.hash) {
      link = StatementLink.source;
      weak =
          'its meaning depends on ${_few(m.unlinked)}, which could not be '
          'linked (unpinned, or a project declaration that does not convert '
          'back)';
    }
    if (link == StatementLink.source && !trustElaboration) {
      records.add(
        record(
          a,
          VerificationStatus.failed,
          axioms: axioms,
          link: link,
          reason:
              'not fully linked: $weak. It holds if Lean elaborated the '
              'generated source; accept that with --trust-elaboration',
        ),
      );
      continue;
    }
    records.add(
      record(a, VerificationStatus.verified, axioms: axioms, link: link),
    );
  }
  return OfflineVerification(records, notes);
}

String _few(List<String> names) => names.length <= 3
    ? names.join(', ')
    : '${names.take(3).join(', ')} and ${names.length - 3} more';

/// The library pins of the pinned Mathlib (`lib/src/kernel/pins/`,
/// generated by `tool/pin_library.dart`): name → declaration digest. Null
/// when they cannot be located (then nothing from the library is linked).
Map<String, String>? loadLibraryPins() {
  try {
    final uri = Isolate.resolvePackageUriSync(
      Uri.parse(
        'package:prooflang/src/kernel/pins/mathlib-${LeanToolchain.mathlibRev}.pins.gz',
      ),
    );
    if (uri == null) return null;
    final file = File.fromUri(uri);
    if (!file.existsSync()) return null;
    return parsePins(utf8.decode(gzip.decode(file.readAsBytesSync())));
  } on Object {
    return null;
  }
}

/// Decides whether the declarations a statement's meaning depends on are
/// genuine (see [verifyOffline], 4.), with results cached per declaration.
final class _MeaningChecker {
  final CheckedCertificate cert;
  final Map<String, ConstRef> known;
  final Map<String, String> pins;
  final _StatementLinker linker;
  final Map<ConstRef, IrDecl> projectDecls;
  final String Function(ConstRef ref) identity;

  _MeaningChecker(
    this.cert,
    this.known,
    this.pins,
    this.linker,
    this.projectDecls,
    this.identity,
  );

  final ExprDigester _digester = ExprDigester();

  /// Per library declaration: matches its pin (true), differs (false),
  /// or has none (absent from [pins]).
  final Map<KName, bool> _pinCache = {};

  /// Per project declaration name: whether it links back by hash.
  final Map<String, bool> _projectCache = {};

  /// Per project definition linked by proof ([_provedLinked]): the native
  /// compilation it was proved equal to, which carries its meaning in
  /// [check]'s closure.
  final Map<KName, Decl> _provedMeaningsCache = {};

  /// The meaning closure of [roots], following each definition linked by
  /// proof through its native compilation ([_provedMeaningsCache]). Such
  /// links are found while checking, so the closure is recomputed until
  /// no new one appears (the meaning of a proved definition is the native
  /// value's, not Lean's `brecOn` and matchers). For [check].
  Set<KName> _closure(List<KName> roots) {
    while (true) {
      final before = _provedMeaningsCache.length;
      final closure = meaningClosure(
        cert.env,
        roots,
        meaningOf: _provedMeaningsCache,
      );
      for (final n in closure) {
        if (known.containsKey('$n')) projectLinked('$n');
      }
      if (_provedMeaningsCache.length == before) return closure;
    }
  }

  ({String? forged, List<String> unlinked}) check(TheoremDecl decl) {
    final roots = <KName>[];
    _constants(decl.type, roots);
    final unlinked = <String>[];
    for (final n in _closure(roots)) {
      final name = '$n';
      if (known.containsKey(name)) {
        if (!projectLinked(name)) unlinked.add(name);
        continue;
      }
      // A project type's recursor: the kernel generated it from the
      // checked type (a `REC` declaration must equal that), so it means
      // what the type means.
      final d = cert.env[n];
      if (d is RecursorDecl &&
          d.all.isNotEmpty &&
          d.all.every((t) => known.containsKey('$t'))) {
        if (!d.all.every((t) => projectLinked('$t'))) unlinked.add(name);
        continue;
      }
      final pin = pins[name];
      if (pin == null) {
        unlinked.add(name);
        continue;
      }
      final ok = _pinCache[n] ??= _digester.decl(cert.env[n]!) == pin;
      if (!ok) return (forged: name, unlinked: unlinked);
    }
    unlinked.sort();
    return (forged: null, unlinked: unlinked);
  }

  /// Whether the certified definition [theirs] is exactly what the native
  /// compiler (`build --native`) makes of the ProofLang definition [ours]:
  /// compilation is deterministic, so equal digests tie its meaning to
  /// ProofLang's — also for the recursive definitions (`Nat.rec`) the
  /// importer cannot convert back.
  bool _nativeLinked(IrDefinition ours, DefinitionDecl theirs) {
    try {
      final (type, value) = _compileNatively(ours, theirs.name);
      final compiled = DefinitionDecl(
        theirs.name,
        const [],
        type,
        value,
        nativeHints(value, cert.env),
      );
      return _digester.decl(compiled) == _digester.decl(theirs);
    } on NativeUnsupported {
      return false;
    } on KernelError {
      // Typing a term of the certificate's environment failed (a nested
      // field's argument, say): not linked, not a crash of the run.
      return false;
    }
  }

  /// Whether the certified definition [theirs], as Lean compiled it
  /// (`brecOn`, matchers: neither convertible back nor equal to the native
  /// compilation), is *proved* equal to ProofLang's definition [ours] at
  /// every argument: [ours] is compiled natively (under a fresh name, into
  /// the certificate's environment), then [linkDefinitionByProof] builds
  /// the proof and the kernel checks it. The compilation is ProofLang's
  /// meaning, so [theirs] has it too.
  bool _provedLinked(IrDefinition ours, DefinitionDecl theirs) {
    if (ours.mutual) return _provedLinkedMutual(ours);
    try {
      // A name the certificate does not declare: it cannot pre-empt it.
      final name = freshName(cert.env, '_prooflang.native.${theirs.name}');
      final (type, value) = _compileNatively(ours, name);
      final native = DefinitionDecl(
        name,
        const [],
        type,
        value,
        nativeHints(value, cert.env),
      );
      Kernel(cert.env).add(native);
      // Only Lean's standard axioms: a certificate's own `congr` declared
      // as an axiom with a forged statement must not link (see
      // [linkDefinitionByProof]).
      if (!linkDefinitionByProof(
        cert.env,
        theirs,
        native,
        allowedAxioms: LeanToolchain.allowedAxioms,
      )) {
        return false;
      }
      _provedMeaningsCache[theirs.name] = native;
      return true;
    } on NativeUnsupported {
      return false;
    } on KernelError {
      return false;
    }
  }

  /// [_provedLinked] for a `mutual definition` [ours] (since 0.53.0): its
  /// component ([NativeElaborator.mutualComponentOf]) compiled natively
  /// under fresh names, and every member's certified definition proved
  /// equal to its compilation at once ([linkMutualDefinitionsByProof]).
  /// The members then all carry their compilation's meaning.
  bool _provedLinkedMutual(IrDefinition ours) {
    // A sibling's link already linked this member (all at once): not
    // compiled and proved again.
    final their = cert.env[cert.name(LeanNames.inEnvironment(ours.ref))];
    if (their != null && _provedMeaningsCache.containsKey(their.name)) {
      return true;
    }
    try {
      final component = _mutualComponent(ours);
      final compiled = _nativeElaborator().mutualDefinitions(component);
      final theirs = <DefinitionDecl>[];
      final natives = <DefinitionDecl>[];
      for (final (i, d) in component.indexed) {
        final their = cert.env[cert.name(LeanNames.inEnvironment(d.ref))];
        if (their is! DefinitionDecl) return false;
        theirs.add(their);
        final (type, value) = compiled[i];
        final native = DefinitionDecl(
          freshName(cert.env, '_prooflang.native.${their.name}'),
          const [],
          type,
          value,
          nativeHints(value, cert.env),
        );
        Kernel(cert.env).add(native);
        natives.add(native);
      }
      if (!linkMutualDefinitionsByProof(
        cert.env,
        theirs,
        natives,
        allowedAxioms: LeanToolchain.allowedAxioms,
      )) {
        return false;
      }
      for (var i = 0; i < theirs.length; i++) {
        _provedMeaningsCache[theirs[i].name] = natives[i];
      }
      return true;
    } on NativeUnsupported {
      return false;
    } on KernelError {
      return false;
    }
  }

  /// The members of [ours]'s `mutual definition` group compiled with it
  /// natively ([NativeElaborator.mutualComponentOf]), in source order.
  /// For [_compileNatively] and [_provedLinkedMutual].
  List<IrDefinition> _mutualComponent(IrDefinition ours) =>
      NativeElaborator.mutualComponentOf(ours, [
        for (final d in projectDecls.values)
          if (d is IrDefinition &&
              d.ref.module == ours.ref.module &&
              d.mutualGroup == ours.mutualGroup)
            d,
      ]);

  /// The kernel type and value the native compiler makes of [ours], named
  /// [name]: on its own, or (a `mutual definition`, since 0.53.0) with the
  /// members it calls and is called by ([mutualComponentOf]), as `build
  /// --native` compiles it. For [_nativeLinked] and [_provedLinked].
  (k.Expr, k.Expr) _compileNatively(IrDefinition ours, KName name) {
    final elaborator = _nativeElaborator();
    if (!ours.mutual) return elaborator.definition(ours, name);
    final component = _mutualComponent(ours);
    final compiled = elaborator.mutualDefinitions(component);
    return compiled[component.indexWhere((d) => d.ref == ours.ref)];
  }

  /// A native elaborator that knows every project constant under its
  /// certificate name, the project's inductive types, and the
  /// certificate's environment (to type equations): what [_nativeLinked],
  /// [_provedLinked], [_nativeLinkedInductive] and
  /// [_nativeLinkedStructure] recompile with. Fresh per use, since
  /// compiling an inductive type registers its names.
  NativeElaborator _nativeElaborator() => NativeElaborator(
    {
      for (final MapEntry(:key, :value) in known.entries)
        if (cert.env[cert.name(key)] != null) value: cert.name(key),
    },
    cert.env,
    {
      for (final d in projectDecls.values)
        if (d is IrInductive) d.ref: d,
    },
    {
      for (final d in projectDecls.values)
        if (d is IrStructure) d.ref: d,
    },
  );

  /// Whether the certified inductive type [theirs] and all its
  /// constructors are exactly what the native compiler makes of the
  /// ProofLang type [ours]: as for [_nativeLinked], deterministic
  /// compilation and equal digests tie them to ProofLang. (Its recursor is
  /// then linked too: the kernel generates it from the checked type.)
  bool _nativeLinkedInductive(IrInductive ours, InductiveDecl theirs) {
    try {
      // The whole mutual group, in source order, as Lean declares it.
      final group = _mutualGroup(ours);
      final (types, allCtors) = _nativeElaborator().inductiveBlock(group, [
        for (final d in group) cert.name(LeanNames.inEnvironment(d.ref)),
      ]);
      final compiled = types.firstWhere((t) => identical(t.name, theirs.name));
      // The derived flags as the certificate has them: the kernel computed
      // them from its type and constructors, which must equal ours.
      final type = InductiveDecl(
        compiled.name,
        compiled.levelParams,
        compiled.type,
        numParams: compiled.numParams,
        numIndices: compiled.numIndices,
        all: compiled.all,
        ctors: compiled.ctors,
        isRec: theirs.isRec,
        isReflexive: theirs.isReflexive,
        numNested: theirs.numNested,
      );
      if (_digester.decl(type) != _digester.decl(theirs)) return false;
      final ctors = [
        for (final c in allCtors)
          if (identical(c.induct, theirs.name)) c,
      ];
      if (ctors.length != theirs.ctors.length) return false;
      for (final c in ctors) {
        final certified = cert.env[c.name];
        if (certified == null) return false;
        final digest = _digester.decl(certified);
        // Since 0.11.0 a constructor takes the type's parameters as
        // implicit, as Lean does; `build --native` before wrote them
        // explicit. Either is the same constructor.
        final explicit = ConstructorDecl(
          c.name,
          c.levelParams,
          _withParamInfo(c.type, c.numParams, k.BinderInfo.defaultInfo),
          induct: c.induct,
          index: c.index,
          numParams: c.numParams,
          numFields: c.numFields,
        );
        if (digest != _digester.decl(c) && digest != _digester.decl(explicit)) {
          return false;
        }
      }
      return true;
    } on NativeUnsupported {
      return false;
    } on KernelError {
      // Typing a term of the certificate's environment failed (a nested
      // field's argument, say): not linked, not a crash of the run.
      return false;
    }
  }

  /// The `mutual` group [d] belongs to: the consecutive mutual inductive
  /// types of its module around it, in source order (just [d] when it is
  /// not mutual). For [_nativeLinkedInductive], which compiles the block.
  List<IrInductive> _mutualGroup(IrInductive d) =>
      NativeElaborator.mutualGroupOf([
        for (final x in projectDecls.values)
          if (x.ref.module == d.ref.module) x,
      ], d);

  /// [type] with the binder info of its first [n] Πs (the type's
  /// parameters) set to [info]: the pre-0.11.0 form of a native
  /// constructor, for [_nativeLinkedInductive].
  static k.Expr _withParamInfo(k.Expr type, int n, k.BinderInfo info) {
    if (n == 0 || type is! k.Pi) return type;
    return k.Pi(
      type.name,
      type.type,
      _withParamInfo(type.body, n - 1, info),
      info,
    );
  }

  /// Lean name of each project constructor → Lean name of its inductive
  /// type, resolved once from [projectDecls]: a constructor is linked
  /// with its type ([projectLinked]).
  late final Map<String, String> _constructorOwnersResolved = {
    for (final d in projectDecls.values)
      if (d is IrInductive)
        for (final c in d.constructors)
          LeanNames.inEnvironment(
            ConstRef(d.ref.module, '${d.ref.name}.${c.name}'),
          ): LeanNames.inEnvironment(
            d.ref,
          )
      // A structure's constructor and projections (its parent ones too),
      // linked with it.
      else if (d is IrStructure)
        for (final part in [
          'mk',
          for (final f in d.fields) f.name,
          ..._parentFieldNames(d),
        ])
          LeanNames.inEnvironment(
            ConstRef(d.ref.module, '${d.ref.name}.$part'),
          ): LeanNames.inEnvironment(
            d.ref,
          ),
  };

  /// Whether the certified structure [theirs] (its type, constructor and
  /// projections) is exactly what the native compiler makes of the
  /// ProofLang structure [ours] ([NativeElaborator.structure]): equal
  /// digests, as for [_nativeLinkedInductive]. For [projectLinked]; the
  /// constructor and projections are then linked with the structure.
  bool _nativeLinkedStructure(IrStructure ours, InductiveDecl theirs) {
    try {
      final (type, ctor, projections) = _nativeElaborator().structure(
        ours,
        theirs.name,
      );
      for (final d in [type, ctor, ...projections]) {
        final certified = cert.env[d.name];
        // The type and constructor determine the structure and must be
        // there. A projection is a definition of its own: the certificate
        // holds it only when a meaning uses it (`Named.toPointed` need
        // not be there for `Named.other`), and then it must match.
        if (certified == null && d is DefinitionDecl) continue;
        if (certified == null ||
            _digester.decl(certified) != _digester.decl(d)) {
          return false;
        }
      }
      return true;
    } on NativeUnsupported {
      return false;
    } on KernelError {
      // Typing a term of the certificate's environment failed (a nested
      // field's argument, say): not linked, not a crash of the run.
      return false;
    }
  }

  /// Whether the certificate's project declaration [name] means the
  /// ProofLang one:
  /// - a definition or axiom converted back has its hash;
  /// - a definition, inductive type or structure (with its constructors and
  ///   projections) is what the native compiler makes of ProofLang's
  ///   (equal digests);
  /// - a definition, or a law (as `λ params, statement`), is proved equal
  ///   to that native compilation ([_provedLinked]).
  ///
  /// Classes link as structures (their projections take `self` as an
  /// instance argument). Instances, as values, are not linked.
  bool projectLinked(String name) => _projectCache[name] ??= () {
    final owner = _constructorOwnersResolved[name];
    if (owner != null) return projectLinked(owner);
    final ref = known[name];
    final ours = ref == null ? null : projectDecls[ref];
    final theirs = cert.env[cert.name(name)];
    if (ref == null || ours == null || theirs == null) return false;
    return switch ((ours, theirs)) {
      (final IrInductive ourType, final InductiveDecl type) =>
        _nativeLinkedInductive(ourType, type),
      (final IrStructure ourType, final InductiveDecl type) =>
        _nativeLinkedStructure(ourType, type),
      // A law is a proposition over its parameters, which Lean declares
      // as a definition: linked as the definition `λ params, statement`.
      (final IrLaw law, final DefinitionDecl def) => _provedLinked(
        law.asDefinition,
        def,
      ),
      (final IrDefinition ourDef, final DefinitionDecl def) =>
        linker.linkDefinition(def, identity(ref), ourDef) ||
            _nativeLinked(ourDef, def) ||
            _provedLinked(ourDef, def),
      (final IrAxiom ax, final AxiomDecl theirAx) => linker.linkAxiom(
        theirAx,
        ax,
      ),
      _ => false,
    };
  }();
}

const manifestFileName = manifestFile;

/// Whether the theorem [t] states an instance (since 0.75.0, `f{i}`): an
/// operator's form at an instance ([Prelude.instanceForms]), or an
/// application giving an instance parameter of its head (typed by
/// [typeOf]) a value rather than a hole. Its statement then does not link
/// by hash ([verifyOffline]'s theorems).
bool _statesInstance(IrTheorem? t, IrTerm? Function(ConstRef ref) typeOf) {
  if (t == null) return false;
  var found = false;
  void visit(IrTerm term) => ir.visitTerm(term, (x, _) {
    if (found) return;
    if (x is IrConst &&
        Prelude.instanceForms.containsValue(Prelude.byRef(x.ref))) {
      found = true;
      return;
    }
    if (x is! IrApp) return;
    final (head, args) = ir.appSpine(x);
    if (head is! IrConst) return;
    var type = typeOf(head.ref);
    for (final a in args) {
      if (type is! IrPi) return;
      if (type.binder.info == BinderInfo.instance && a is! IrHole) {
        found = true;
        return;
      }
      type = type.body;
    }
  });
  for (final c in t.context) {
    visit(c.binder.type);
  }
  visit(t.statement);
  return found;
}

String _declarationOf(AuditTarget a) => switch (a.obligation.origin) {
  TheoremOrigin(:final theorem) => theorem.qualified,
  InstanceLawOrigin(:final instance, :final law) =>
    '${instance.qualified}.$law',
};

/// The axioms [name] depends on, transitively (types and values), by Lean
/// name — `sorryAx` among them for an incomplete proof.
Set<String> _axiomsOf(
  KernelEnv env,
  KName name,
  Map<KName, Set<String>> cache,
) {
  final seen = <KName>{};
  final out = <String>{};
  final stack = [name];
  while (stack.isNotEmpty) {
    final n = stack.removeLast();
    if (!seen.add(n)) continue;
    final hit = cache[n];
    if (hit != null && !identical(n, name)) {
      out.addAll(hit);
      continue;
    }
    final d = env[n];
    if (d == null) continue;
    if (d is AxiomDecl) out.add('${d.name}');
    for (final e in _exprsOf(d)) {
      _constants(e, stack);
    }
  }
  cache[name] = out;
  return out;
}

Iterable<k.Expr> _exprsOf(Decl d) sync* {
  yield d.type;
  switch (d) {
    case DefinitionDecl(:final value) ||
        TheoremDecl(:final value) ||
        OpaqueDecl(:final value):
      yield value;
    case RecursorDecl(:final rules):
      for (final r in rules) {
        yield r.rhs;
      }
    case ConstructorDecl(:final induct):
      yield k.Const(induct, const []);
    case InductiveDecl(:final ctors):
      for (final c in ctors) {
        yield k.Const(c, const []);
      }
    default:
  }
}

void _constants(k.Expr e, List<KName> out) {
  final seen = <k.Expr>{};
  void go(k.Expr x) {
    if (!seen.add(x)) return;
    switch (x) {
      case k.Const(:final name):
        out.add(name);
      case k.App(:final fn, :final arg):
        go(fn);
        go(arg);
      case k.Lam(:final type, :final body) || k.Pi(:final type, :final body):
        go(type);
        go(body);
      case k.Let(:final type, :final value, :final body):
        go(type);
        go(value);
        go(body);
      case k.Proj(:final struct, :final of):
        out.add(struct);
        go(of);
      default:
    }
  }

  go(e);
}

enum _Link { hash, source, mismatch }

/// A certified declaration converted back, with the hash of its converter
/// ([LeanToIr.hashDecl]). For [_StatementLinker].
typedef _Converted = ({
  ImportedModule module,
  String Function(IrDecl decl) hash,
});

/// The types whose `≤`, `max` and `min` are `⊆`, `∪` and `∩`. For
/// [_StatementLinker]'s comparison in set notation.
final Set<ConstRef> _collectionTypes = {Prelude.set.ref, Prelude.finset.ref};

/// The names of [d]'s parent subobject fields as Lean declares them
/// (`toBase` for `extends Base`), as [NativeElaborator.structure] compiles
/// them. Used by [verifyOffline] (the linker's parent projections) and
/// [_MeaningChecker] (a parent projection is linked with its structure).
List<String> _parentFieldNames(IrStructure d) => [
  for (final parent in d.parents)
    if (ir.appSpine(parent).$1 case IrConst(:final ref))
      'to${ref.name.split('.').last}',
];

/// Converts a certified theorem's statement back to ProofLang (through the
/// importer, as `import-lean` does) and compares semantic hashes.
final class _StatementLinker {
  final CheckedCertificate cert;
  final Map<String, ConstRef> known;
  final String Function(ConstRef ref) identity;
  final IrTerm? Function(ConstRef ref) typeOf;

  /// The project's projection externs (`Environment.projection`, since
  /// 0.85.0), so the ProofLang side's expected hashes ([_hasher]) read a
  /// projection at its constructor as its field, as the elaborator's do.
  final ir.ProjectionLookup? projectionOf;

  /// Those externs by Lean name, for the converter's side
  /// ([LeanToIr.knownLeanProjections]): a certified statement holding one
  /// at its constructor then hashes as its field too. Filled by
  /// [verifyOffline].
  final Map<String, ({String constructor, int params, int field})>
  leanProjections = {};

  /// The project's extern of a reference, or null. For [_levelParamsIn].
  final IrExtern? Function(ConstRef ref) externOf;

  _StatementLinker(
    this.cert,
    this.known,
    this.identity,
    this.typeOf, {
    required this.externOf,
    this.projectionOf,
  });

  /// The universe parameters the externs [terms] mention declare, by Lean
  /// name (since 0.142.0), those their own types mention too: what the
  /// converter reads each stated level by ([LeanToIr.knownLevelParams]).
  /// Those of these very terms, as two modules may declare one Lean constant
  /// with its levels and without. For [link], [linkDefinition] and
  /// [linkAxiom].
  Map<String, List<String>> _levelParamsIn(Iterable<IrTerm> terms) {
    final found = <String, List<String>>{};
    final seen = <ConstRef>{};
    void walk(IrTerm term) {
      for (final ref in ir.referencedConstants(term)) {
        if (!seen.add(ref)) continue;
        final extern = externOf(ref);
        if (extern == null) continue;
        if (extern.levelParams.isNotEmpty) {
          found[extern.leanName] = extern.levelParams;
        }
        for (final p in extern.params) {
          walk(p.binder.type);
        }
        walk(extern.type);
      }
    }

    terms.forEach(walk);
    return found;
  }

  /// [read], a certified term converted back with every declared level stated,
  /// with the levels dropped that [ours], the ProofLang term, leaves for Lean
  /// to infer (since 0.142.0): a level the source states is compared, one it
  /// does not state is not, as none was before. Both in canonical form, whose
  /// constants are then met in one order where the two mean the same; as it is
  /// where they do not match up. For [_atSourceLevels].
  static IrTerm _droppingUnstated(IrTerm read, IrTerm ours) {
    List<IrConst> constants(IrTerm term) {
      final found = <IrConst>[];
      ir.transformTerm(term, (t, _) {
        if (t is IrConst) found.add(t);
        return null;
      });
      return found;
    }

    final canonical = Canonical.term(read);
    final theirs = constants(canonical);
    final sources = constants(Canonical.term(ours));
    if (theirs.length != sources.length) return read;
    var i = 0;
    return ir.transformTerm(canonical, (t, _) {
      if (t is! IrConst) return null;
      return sources[i++].levels.isEmpty ? IrConst(t.ref, span: t.span) : t;
    });
  }

  /// [read], a certified theorem or definition converted back, at the levels
  /// [ours] states ([_droppingUnstated]). Itself where none is stated. For
  /// [link], [linkDefinition] and [linkAxiom].
  static IrDecl _atSourceLevels(IrDecl read, IrDecl ours) {
    switch ((read, ours)) {
      case (final IrTheorem read, final IrTheorem ours):
        // Closed: a parameter of one may be a `∀` of the other's statement.
        return IrTheorem(
          read.ref,
          context: const [],
          statement: _droppingUnstated(
            Canonical.closeTelescope(read.context, read.statement),
            Canonical.closeTelescope(ours.context, ours.statement),
          ),
        );
      case (final IrDefinition read, final IrDefinition ours)
          when read.params.length == ours.params.length:
        return IrDefinition(
          read.ref,
          params: [
            for (final (i, p) in read.params.indexed)
              IrContextEntry(
                p.binder.withType(
                  _droppingUnstated(p.binder.type, ours.params[i].binder.type),
                ),
                p.kind,
                span: p.span,
              ),
          ],
          type: _droppingUnstated(read.type, ours.type),
          value: _droppingUnstated(read.value, ours.value),
          recursive: read.recursive,
        );
      default:
        return read;
    }
  }

  /// The hasher of the ProofLang side's expected hashes, as the
  /// elaborator's.
  late final SemanticHasher _hasher = SemanticHasher(
    identity,
    projectionOf: projectionOf,
  );

  /// The project structures' projection functions, for converting field
  /// accesses back ([LeanToIr.knownProjections]). Filled by
  /// [verifyOffline]; classes are left out (their fields elaborate as
  /// constants, not field accesses).
  final Map<String, (ConstRef, String, int)> projections = {};

  /// The project structures' fields, for converting kernel projections
  /// back ([LeanToIr.knownStructureFields]). Filled by [verifyOffline],
  /// for structures without parents (Lean numbers fields after a
  /// parent's); classes are left out.
  final Map<String, (ConstRef, List<String>)> structureFields = {};

  /// The project structures' parent projections (`Ext.toBase`), for
  /// folding inherited field accesses back ([LeanToIr.
  /// knownParentProjections]). Filled by [verifyOffline].
  final Map<String, (ConstRef, int)> parentProjections = {};

  /// The polymorphic library constants of the project's externs, by Lean
  /// name: their implicit leading arguments, required and dropped when
  /// converting back ([LeanToIr.knownImplicitArguments]). Filled by
  /// [verifyOffline] from [polymorphicExterns].
  final Map<String, List<String>> implicitArguments = {};

  /// Those constants, by Lean name: the externs they convert back to.
  /// Beside [known] (not in it: they are the library's, pinned, not
  /// project declarations to link). Filled by [verifyOffline].
  final Map<String, ConstRef> externConstants = {};

  /// [known] and [externConstants], as [LeanToIr] takes them.
  Map<String, ConstRef> get _knownConstants =>
      externConstants.isEmpty ? known : {...known, ...externConstants};

  /// How the certified theorem [decl] links to the ProofLang one [ours],
  /// whose hash is [expected].
  _Link link(TheoremDecl decl, String? expected, IrTheorem? ours) {
    if (expected == null) return _Link.source;
    final export = LeanExport(
      module: 'Offline',
      declarations: [_leanDecl(decl)],
      constants: _closure(decl),
    );
    final levelParams = _levelParamsIn([
      if (ours != null) ...[
        for (final e in ours.context) e.binder.type,
        ours.statement,
      ],
    ]);
    // The certified statement converted back, null when it does not convert.
    _Converted? convert({required bool readSetOperators}) {
      try {
        final converter = LeanToIr(
          export,
          module: 'Offline',
          knownLevelParams: levelParams,
          knownConstants: _knownConstants,
          knownHash: identity,
          knownInstancePositions: _instancePositions,
          knownType: typeOf,
          knownProjections: projections,
          knownStructureFields: structureFields,
          knownParentProjections: parentProjections,
          knownImplicitArguments: implicitArguments,
          knownLeanProjections: leanProjections,
          keepImplicitTheoremBinders: true,
          stateLocalInstances: false,
          readSetOperators: readSetOperators,
        );
        final imported = converter.convert();
        return imported.theorems.length == 1
            ? (module: imported, hash: converter.hashDecl)
            : null;
      } on Object {
        return null;
      }
    }

    final imported = convert(readSetOperators: true);
    if (imported == null) return _Link.source;
    final t = imported.module.theorems.single;
    final h = imported.module.hashes[t.ref];
    if (h == null) return _Link.source;
    lastStatement = const IrPrinter().sequent(t.context, t.statement);
    if (h == expected) return _Link.hash;
    final linked =
        ours != null &&
        _linksOtherwise(
          t,
          imported.hash,
          () => convert(readSetOperators: false)?.module.theorems.single,
          ours,
          expected,
          statesLevels: levelParams.isNotEmpty,
        );
    return linked ? _Link.hash : _Link.mismatch;
  }

  /// Whether [read], the certified declaration converted back, means [ours]
  /// though its hash is not [expected], [ours]'s: at the levels [ours] states
  /// ([_atSourceLevels], since 0.142.0, with [statesLevels]: some extern of
  /// it declares its levels), or in set notation ([_linksInSetNotation], with
  /// [convertPlain]), or both. [hashOfRead] is the converter's hash, which
  /// knows the externs it made. For [link], [linkDefinition] and [linkAxiom].
  bool _linksOtherwise(
    IrDecl read,
    String Function(IrDecl decl) hashOfRead,
    IrDecl? Function() convertPlain,
    IrDecl ours,
    String expected, {
    required bool statesLevels,
  }) {
    IrDecl atLevels(IrDecl d) => statesLevels ? _atSourceLevels(d, ours) : d;
    final leveled = atLevels(read);
    if (statesLevels && hashOfRead(leveled) == expected) return true;
    return _linksInSetNotation(leveled, () {
      final plain = convertPlain();
      return plain == null ? null : atLevels(plain);
    }, ours);
  }

  /// Whether the certified declaration, converted back as [read] (its set
  /// operators read as `⊆`, `∪`, `∩`), means [ours] once both write a set's
  /// or a finite set's `≤`, `max` and `min` as those operators (since
  /// 0.131.0). Lean's term is one for `s ⊆ t` and `s ≤ t`, so a source that
  /// writes `≤` has another hash than [read], and was taken for another
  /// statement.
  ///
  /// In the source, though, `≤` is whichever instance search finds: with `o:
  /// LE(Set(ℕ))` in scope it is `o`'s, not `⊆`, and a certificate about `⊆`
  /// must not pass for it. So only where nothing else may provide it, told
  /// on the certified side, whose binders are the source's (both hash
  /// alike): [convertPlain] converts the same term with
  /// [LeanToIr.readSetOperators] off, which states or refuses the instance
  /// (`le{SetInstLE}(s, t)`) where another may compete. Rewritten, it equals
  /// [read] exactly when every such operator is a set's own, and is the one
  /// search finds.
  ///
  /// For [link], [linkDefinition] and [linkAxiom], where the declaration's
  /// own hash differs.
  bool _linksInSetNotation(
    IrDecl read,
    IrDecl? Function() convertPlain,
    IrDecl ours,
  ) {
    final meaning = _hasher.hashDecl(read);
    if (_hashInSetNotation(ours) != meaning) return false;
    final plain = convertPlain();
    return plain != null && _hashInSetNotation(plain) == meaning;
  }

  /// The hash of [decl] with `≤`, `max` and `min` at a `Set` or a `Finset`
  /// written as `⊆`, `∪` and `∩`. For [_linksInSetNotation], which tells
  /// when that keeps the meaning.
  String _hashInSetNotation(IrDecl decl) {
    bool isCollection(IrTerm type) {
      final (head, args) = ir.appSpine(type);
      return head is IrConst &&
          args.length == 1 &&
          _collectionTypes.contains(head.ref);
    }

    IrTerm rewrite(IrTerm term) => ir.transformTerm(term, (t, _) {
      if (t
          case IrBinary(
            op: IrBinaryOp.le,
            :final left,
            :final right,
            at: final at?,
          )
          when isCollection(at)) {
        return IrBinary(IrBinaryOp.subset, rewrite(left), rewrite(right));
      }
      if (t is! IrApp) return null;
      final (head, args) = ir.appSpine(t);
      if (head is! IrConst || args.length != 3 || !isCollection(args[0])) {
        return null;
      }
      final op = switch (Prelude.byRef(head.ref)?.leanName) {
        'max' => IrBinaryOp.union,
        'min' => IrBinaryOp.inter,
        _ => null,
      };
      return op == null
          ? null
          : IrBinary(op, rewrite(args[1]), rewrite(args[2]));
    });
    List<IrContextEntry> entries(List<IrContextEntry> context) => [
      for (final e in context)
        IrContextEntry(
          IrBinder(e.binder.name, rewrite(e.binder.type), info: e.binder.info),
          e.kind,
          span: e.span,
        ),
    ];
    return _hasher.hashDecl(switch (decl) {
      IrTheorem() => IrTheorem(
        decl.ref,
        context: entries(decl.context),
        statement: rewrite(decl.statement),
      ),
      IrDefinition() => IrDefinition(
        decl.ref,
        params: entries(decl.params),
        type: rewrite(decl.type),
        value: rewrite(decl.value),
        recursive: decl.recursive,
      ),
      _ => decl,
    });
  }

  /// The last linked statement, printed (for explaining a mismatch).
  String lastStatement = '';

  /// [d] (declared as [source]) converted back to ProofLang, null when it
  /// does not convert; with [stateLocalInstances], as an import writes a
  /// definition's body (`le{x}(a, b)`). For [linkDefinition] and
  /// [linkAxiom].
  _Converted? _convert(
    LeanDecl d,
    Decl source, {
    required Map<String, List<String>> levelParams,
    bool stateLocalInstances = false,
    bool readSetOperators = true,
  }) {
    try {
      final converter = LeanToIr(
        LeanExport(
          module: 'Offline',
          declarations: [d],
          constants: _closure(source),
        ),
        module: 'Offline',
        knownLevelParams: levelParams,
        knownConstants: _knownConstants,
        knownHash: identity,
        knownInstancePositions: _instancePositions,
        knownType: typeOf,
        definitionArity: arityOf,
        knownProjections: projections,
        knownStructureFields: structureFields,
        knownParentProjections: parentProjections,
        knownImplicitArguments: implicitArguments,
        knownLeanProjections: leanProjections,
        stateLocalInstances: stateLocalInstances,
        readSetOperators: readSetOperators,
      );
      return (module: converter.convert(), hash: converter.hashDecl);
    } on Object {
      return null;
    }
  }

  /// How many parameters ProofLang declared for the project definition
  /// with this Lean name (set by [verifyOffline]).
  int? Function(String leanName) arityOf = (_) => null;

  /// Whether the certified definition [d], converted back (its body too),
  /// has the ProofLang definition's hash [expected]. A body Lean compiled
  /// (recursion, `match`) does not convert back: false. Converted both ways
  /// an author may write its operators (since 0.129.0): plain (`b ≤ a`), or
  /// at the definition's own instance, as imports do (`le{x}(b, a)`).
  /// [ours] is the ProofLang definition, for [_hashInSetNotation].
  bool linkDefinition(DefinitionDecl d, String expected, IrDefinition ours) {
    final lean = _leanDecl(d, value: d.value);
    final levelParams = _levelParamsIn([
      for (final e in ours.params) e.binder.type,
      ours.type,
      ours.value,
    ]);
    for (final stated in const [false, true]) {
      final imported = _convert(
        lean,
        d,
        levelParams: levelParams,
        stateLocalInstances: stated,
      );
      if (imported == null || imported.module.definitions.length != 1) {
        continue;
      }
      final read = imported.module.definitions.single;
      if (imported.module.hashes[read.ref] == expected) return true;
      if (levelParams.isNotEmpty &&
          imported.hash(_atSourceLevels(read, ours)) == expected) {
        return true;
      }
    }
    final imported = _convert(lean, d, levelParams: levelParams);
    return imported != null &&
        imported.module.definitions.length == 1 &&
        _linksOtherwise(
          imported.module.definitions.single,
          imported.hash,
          () => _convert(
            lean,
            d,
            levelParams: levelParams,
            readSetOperators: false,
          )?.module.definitions.singleOrNull,
          ours,
          expected,
          statesLevels: levelParams.isNotEmpty,
        );
  }

  /// Whether the certified axiom [d] states the ProofLang axiom [ours]
  /// (compared as theorems: the same context and statement).
  bool linkAxiom(AxiomDecl d, IrAxiom ours) {
    final asTheorem = LeanDecl(
      name: '${d.name}',
      kind: 'theorem',
      levelParams: [for (final l in d.levelParams) '$l'],
      type: _leanExpr(d.type),
    );
    final levelParams = _levelParamsIn([
      for (final e in ours.context) e.binder.type,
      ours.statement,
    ]);
    final imported = _convert(asTheorem, d, levelParams: levelParams);
    if (imported == null || imported.module.theorems.length != 1) return false;
    final asOurs = IrTheorem(
      ours.ref,
      context: ours.context,
      statement: ours.statement,
    );
    final read = imported.module.theorems.single;
    final expected = _hasher.hashDecl(asOurs);
    return imported.module.hashes[read.ref] == expected ||
        _linksOtherwise(
          read,
          imported.hash,
          () => _convert(
            asTheorem,
            d,
            levelParams: levelParams,
            readSetOperators: false,
          )?.module.theorems.singleOrNull,
          asOurs,
          expected,
          statesLevels: levelParams.isNotEmpty,
        );
  }

  List<bool> _instancePositions(ConstRef ref) {
    final out = <bool>[];
    var t = typeOf(ref);
    while (t is IrPi) {
      out.add(t.binder.info == BinderInfo.instance);
      t = t.body;
    }
    return out;
  }

  /// The constants [decl]'s type (and a definition's value) mention, and
  /// theirs, transitively (their types only): what the importer needs to
  /// type externs.
  Map<String, LeanDecl> _closure(Decl decl) {
    final out = <String, LeanDecl>{};
    final stack = <KName>[];
    _constants(decl.type, stack);
    if (decl is DefinitionDecl) _constants(decl.value, stack);
    while (stack.isNotEmpty) {
      final n = stack.removeLast();
      final key = '$n';
      if (out.containsKey(key)) continue;
      final d = cert.env[n];
      if (d == null) continue;
      out[key] = _leanDecl(d);
      _constants(d.type, stack);
    }
    return out;
  }
}

LeanDecl _leanDecl(Decl d, {k.Expr? value}) => LeanDecl(
  value: value == null ? null : _leanExpr(value),
  name: '${d.name}',
  kind: switch (d) {
    AxiomDecl() => 'axiom',
    DefinitionDecl() => 'definition',
    TheoremDecl() => 'theorem',
    OpaqueDecl() => 'opaque',
    QuotDecl() => 'quotient',
    InductiveDecl() => 'inductive',
    ConstructorDecl() => 'constructor',
    RecursorDecl() => 'recursor',
  },
  levelParams: [for (final l in d.levelParams) '$l'],
  type: _leanExpr(d.type),
);

LeanLevel _leanLevel(Level l) => switch (l) {
  LZero() => const LeanLevelZero(),
  LSucc(:final of) => LeanLevelSucc(_leanLevel(of)),
  LMax(:final a, :final b) => LeanLevelMax(_leanLevel(a), _leanLevel(b)),
  LIMax(:final a, :final b) => LeanLevelIMax(_leanLevel(a), _leanLevel(b)),
  LParam(:final name) => LeanLevelParam('$name'),
};

LeanBinderInfo _leanBinder(k.BinderInfo i) => switch (i) {
  k.BinderInfo.defaultInfo => LeanBinderInfo.defaultInfo,
  k.BinderInfo.implicit => LeanBinderInfo.implicit,
  k.BinderInfo.strictImplicit => LeanBinderInfo.strictImplicit,
  k.BinderInfo.instImplicit => LeanBinderInfo.instImplicit,
};

LeanExpr _leanExpr(k.Expr e) => switch (e) {
  k.BVar(:final index) => LeanBVar(index),
  k.Sort(:final level) => LeanSort(_leanLevel(level)),
  k.Const(:final name, :final levels) => LeanConst('$name', [
    for (final l in levels) _leanLevel(l),
  ]),
  k.App(:final fn, :final arg) => LeanApp(_leanExpr(fn), _leanExpr(arg)),
  k.Lam(:final name, :final info, :final type, :final body) => LeanLam(
    '$name',
    _leanBinder(info),
    _leanExpr(type),
    _leanExpr(body),
  ),
  k.Pi(:final name, :final info, :final type, :final body) => LeanPi(
    '$name',
    _leanBinder(info),
    _leanExpr(type),
    _leanExpr(body),
  ),
  k.Let(:final name, :final type, :final value, :final body) => LeanLet(
    '$name',
    _leanExpr(type),
    _leanExpr(value),
    _leanExpr(body),
  ),
  k.NatLit(:final value) => LeanNatLit(value),
  k.StrLit(:final value) => LeanStrLit(value),
  k.Proj(:final struct, :final index, :final of) => LeanProj(
    '$struct',
    index,
    _leanExpr(of),
  ),
  k.FVar() => const LeanOpaque('free variable'),
};
