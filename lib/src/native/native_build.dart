// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';
import 'dart:isolate';

import 'package:crypto/crypto.dart';
import 'package:path/path.dart' as p;

import '../ir/ir_decl.dart';
import '../ir/ir_term.dart';
import '../kernel/kernel_certificate.dart';
import '../kernel/kernel_check.dart';
import '../kernel/kernel_env.dart';
import '../kernel/kernel_expr.dart';
import '../kernel/kernel_name.dart';
import '../kernel/kernel_pins.dart';
import '../kernel/kernel_type_checker.dart';
import '../kernel/kernel_writer.dart';
import '../lean/certificate_export.dart';
import '../lean/lean_codegen.dart';
import '../lean/lean_names.dart';
import '../lean/toolchain.dart';
import '../proof/proof_planner.dart';
import '../std/prelude.dart';
import '../version.dart';
import 'native_cache.dart';
import 'native_elaborator.dart';
import 'native_externs.dart';
import 'native_prover.dart';
import 'native_plans.dart';

/// What `build --native` did: per obligation (by Lean name), proved
/// natively, or why not (it then needs Lean).
final class NativeBuildResult {
  final List<String> proved;
  final Map<String, String> unproved;

  /// With `--explain` (since 0.37.0), for the [unproved] obligations: the
  /// failing step's goal and what was tried there, one indented line each
  /// (`  goal: …`, `  tried: …`). Printed by the CLI, not recorded in the
  /// manifest.
  final Map<String, List<String>> explanations;

  /// How long each obligation the prover worked on took, in milliseconds
  /// (since 0.47.0; not those the cache answered): the CLI's `--explain`
  /// names the slowest.
  final Map<String, int> timings;

  /// How many obligations the proof cache answered, and how many it did
  /// not (since 0.47.0; both 0 without a cache).
  final int cacheHits, cacheMisses;

  NativeBuildResult(
    this.proved,
    this.unproved, {
    this.explanations = const {},
    this.timings = const {},
    this.cacheHits = 0,
    this.cacheMisses = 0,
  });
}

/// The `Init` snapshot is missing or does not check: `build --native`
/// cannot run (reported as a plain error, not a crash).
final class NativeSnapshotError implements Exception {
  final String message;

  NativeSnapshotError(this.message);

  @override
  String toString() => message;
}

/// The `Init` snapshot native proofs are checked against
/// (`lib/src/native/init_snapshot.plcert`, a certificate exported from
/// Lean once, proofs included, and re-checked by the kernel every time: it
/// needs no trust).
List<String> loadInitSnapshot() => _loadSnapshot('init_snapshot.plcert');

/// The Mathlib snapshot (`lib/src/native/mathlib_snapshot.plcert.gz`, the
/// ℝ snapshot of 0.16.0): the `Init` snapshot's roots, ℝ's and sets'
/// constants as Lean elaborates their terms with Mathlib, the `Set` lemmas
/// `by:` blocks cite, and the facts of `NativeReal.lean`. Exported from
/// Lean with Mathlib once, and re-checked by the kernel every time, like
/// the `Init` one. It is several times larger (11035 declarations, 3.8 s
/// to check), so
/// [buildNative] uses it only for projects that need it ([usesMathlib]).
List<String> loadMathlibSnapshot() =>
    _loadSnapshot('mathlib_snapshot.plcert.gz');

/// The lines of the snapshot [file] in `lib/src/native/` (gunzipped when
/// it ends in `.gz`). For [loadInitSnapshot] and [loadMathlibSnapshot].
List<String> _loadSnapshot(String file) {
  final uri = Isolate.resolvePackageUriSync(
    Uri.parse('package:prooflang/src/native/$file'),
  );
  if (uri == null) {
    throw NativeSnapshotError('cannot locate the native snapshot $file');
  }
  try {
    final f = File.fromUri(uri);
    if (!file.endsWith('.gz')) return f.readAsLinesSync();
    return const LineSplitter().convert(
      utf8.decode(gzip.decode(f.readAsBytesSync())),
    );
  } on FileSystemException catch (e) {
    throw NativeSnapshotError(
      'cannot read the native snapshot $file: ${e.message}',
    );
  } on FormatException catch (e) {
    // A damaged or truncated `.gz` (or a placeholder in its place).
    throw NativeSnapshotError(
      'cannot read the native snapshot $file: ${e.message}',
    );
  }
}

/// The digest of the native prover's sources (`lib/src/native/*.dart`),
/// so a cached failure is tried again once the prover changes, within a
/// version too (since 0.47.0); a fresh value, never matching, when they
/// cannot be read. For [buildNative]'s [NativeProofCache] context.
String _nativeSourcesDigest() {
  try {
    final uri = Isolate.resolvePackageUriSync(
      Uri.parse('package:prooflang/src/native/native_prover.dart'),
    );
    if (uri == null) throw const FileSystemException('unresolved');
    final files =
        Directory(p.dirname(File.fromUri(uri).path))
            .listSync()
            .whereType<File>()
            .where((f) => f.path.endsWith('.dart'))
            .toList()
          ..sort((a, b) => a.path.compareTo(b.path));
    final bytes = <int>[for (final f in files) ...f.readAsBytesSync()];
    return sha256.convert(bytes).toString();
  } on FileSystemException {
    return 'unreadable ${DateTime.now().microsecondsSinceEpoch}';
  }
}

/// Whether any of the generated modules [outputs] uses ℝ or sets: then
/// [buildNative] needs the Mathlib snapshot ([loadMathlibSnapshot]). The
/// code generator imports their library modules (`Prelude.real`'s,
/// `Prelude.set`'s) exactly when a module mentions them, so the import
/// lines tell.
bool usesMathlib(List<LeanModuleOutput> outputs) {
  final imports = {
    for (final entry in [Prelude.real, Prelude.set])
      for (final i in entry.leanImports) 'import $i',
  };
  return outputs.any(
    (o) => const LineSplitter()
        .convert(o.text)
        .any((line) => imports.contains(line.trim())),
  );
}

/// The snapshot ([mathlib]: the Mathlib one), checked by the kernel, and
/// the digest of its text (since 0.47.0, for [NativeProofCache]'s keys);
/// [NativeSnapshotError] if it does not check.
(CheckedCertificate, String) _checkedSnapshot({bool mathlib = false}) {
  try {
    final lines = mathlib ? loadMathlibSnapshot() : loadInitSnapshot();
    final digest = sha256.convert(utf8.encode(lines.join('\n'))).toString();
    return (checkCertificate(lines), digest);
  } on CertificateError catch (e) {
    throw NativeSnapshotError('the native snapshot does not check: $e');
  } on KernelError catch (e) {
    throw NativeSnapshotError('the native snapshot does not check: $e');
  }
}

/// Builds without Lean: proves what it can of [outputs]' obligations with
/// [NativeProver], checks each proof with ProofLang's kernel, and writes a
/// certificate of them (with the `Init` snapshot they rest on) into
/// [certificateDir] — the same format `build --certify` writes, so
/// `verify --offline` checks both alike.
///
/// [outputs] are the generated Lean modules (code generation needs no
/// Lean); their text hashes go into the manifest, as for any certificate.
/// [scriptsUsed] are the search scripts that generation replayed.
NativeBuildResult buildNative({
  required List<IrModule> modules,
  required List<LeanModuleOutput> outputs,
  required String certificateDir,
  Map<String, String> scriptsUsed = const {},
  bool explain = false,
  String? cacheDirectory,
}) {
  // Library constants a project names itself (`extern … = Nat.Prime`) are
  // Mathlib's: the Mathlib snapshot too.
  final externs = modules.any((m) => m.decls.any((d) => d is IrExtern));
  // So are the classes of instance parameters (`inst: Group(G)`).
  final instances = modules.any(
    (m) => m.obligations.any(
      (o) => o.context.any((e) => e.kind == ContextKind.instance),
    ),
  );
  final (snapshot, snapshotDigest) = _checkedSnapshot(
    mathlib: externs || instances || usesMathlib(outputs),
  );
  // The earlier build's proofs and verdicts (since 0.47.0), each proof
  // re-checked by the kernel: [NativeProofCache].
  final cache = cacheDirectory == null
      ? null
      : NativeProofCache.open(
          cacheDirectory,
          prooflangVersion,
          snapshotDigest,
          // A cached failure stands only for the same modules and prover.
          context: sha256
              .convert(
                utf8.encode(
                  [
                    for (final o in outputs) moduleTextHash(o.text),
                    _nativeSourcesDigest(),
                  ].join('\n'),
                ),
              )
              .toString(),
        );
  // How long each obligation took (since 0.47.0), for `--explain`.
  final timings = <String, int>{};
  final kernel = Kernel(snapshot.env);
  // `--explain` (since 0.37.0): the prover records what it tries, and a
  // failure's reason lists it.
  final prover = NativeProver(snapshot.env)..explaining = explain;
  final elaborator = NativeElaborator(null, snapshot.env);
  final proved = <String>[];
  final unproved = <String, String>{};
  final explanations = <String, List<String>>{};
  final ids = <String, String>{};
  final byName = {for (final m in modules) m.name: m};

  for (final o in outputs) {
    // The module's inductive types and definitions first, in order (its
    // theorems may mention them): each one the fragment covers becomes a
    // kernel declaration.
    final decls = byName[o.proofLangModule]?.decls ?? const <IrDecl>[];
    for (final d in decls) {
      if (d is IrStructure) {
        _addStructure(d, elaborator, kernel);
        continue;
      }
      // `extern Name = Lean.name`: the library's constant itself, when the
      // snapshot has it (`Nat.Prime`); its meaning is checked against the
      // pins like any library constant.
      if (d is IrExtern && !d.isClass) {
        final name = KName.parse(d.leanName);
        final library = kernel.env[name];
        // One that declares its levels (since 0.142.0): the native build
        // compiles no universe-polymorphic constant, and dropping the level a
        // use states would prove another statement than Lean checks.
        if (d.levelParams.isNotEmpty) {
          elaborator.failures[d.ref] =
              '${d.leanName} states its universe levels, which needs Lean';
          continue;
        }
        // A polymorphic constant ProofLang knows at one type (since 0.36.0,
        // [polymorphicExterns]: `sSup` at ℝ): the snapshot's helper,
        // `ProofLang.Native.Real.extern.sSup := @SupSet.sSup ℝ _`, when the
        // extern is declared at that type and the helper is the expected
        // term (Lean's elaboration of `sSup S`).
        if (polymorphicExterns[d.leanName] case final known?) {
          final helper = kernel.env[known.helper];
          if (known.matchesSignature(d) &&
              helper is DefinitionDecl &&
              helper.value == known.term) {
            elaborator.externTerms[d.ref] = helper.value;
          } else {
            elaborator.failures[d.ref] =
                '${d.leanName} is polymorphic, and the native snapshot has no '
                'instance of it at this type';
          }
          continue;
        }
        // Any other polymorphic constant (universe parameters, or implicit
        // or instance arguments the elaborator would leave out) is not
        // compiled: applied to the extern's arguments alone, it would be
        // ill-typed.
        if (library != null &&
            (library.levelParams.isNotEmpty ||
                implicitLeadingBinders(library.type) > 0)) {
          elaborator.failures[d.ref] =
              '${d.leanName} is polymorphic, and the native snapshot has no '
              'instance of it';
          continue;
        }
        if (library != null) {
          elaborator.constants[d.ref] = name;
        } else {
          elaborator.failures[d.ref] =
              '${d.leanName} is not in the native snapshot';
        }
        continue;
      }
      if (d is IrInductive) {
        final group = NativeElaborator.mutualGroupOf(decls, d);
        // A mutual group is added once, at its first type.
        if (identical(group.first, d)) {
          addNativeInductives(group, elaborator, kernel);
          prover.projectInductives.addAll(elaborator.inductiveNames);
        }
        continue;
      }
      // A mutual definition group (since 0.53.0), compiled once, at its
      // first member: the block recursor at each member's type.
      if (d case IrDefinition(:final mutualGroup?)) {
        final group = NativeElaborator.mutualComponentOf(d, [
          for (final x in decls)
            if (x is IrDefinition && x.mutualGroup == mutualGroup) x,
        ]);
        if (!identical(group.first, d)) continue;
        try {
          final compiled = elaborator.mutualDefinitions(group);
          for (final (i, member) in group.indexed) {
            final name = KName.parse(LeanNames.declaration(member.ref));
            final (type, value) = compiled[i];
            kernel.add(
              DefinitionDecl(
                name,
                const [],
                type,
                value,
                nativeHints(value, snapshot.env),
              ),
            );
            elaborator.constants[member.ref] = name;
            prover.projectDefinitions.add(name);
            if (member.recursive) prover.recursiveDefinitions.add(name);
          }
        } on NativeUnsupported catch (e) {
          for (final member in group) {
            elaborator.constants.remove(member.ref);
            elaborator.failures[member.ref] = e.reason;
          }
        } on KernelError catch (e) {
          for (final member in group) {
            elaborator.constants.remove(member.ref);
            elaborator.failures[member.ref] =
                'its compilation did not check ($e)';
          }
        }
        continue;
      }
      // A law is a proposition over its parameters, as Lean declares it:
      // the definition `λ params, statement` (instance laws mention it).
      final definition = switch (d) {
        IrDefinition() => d,
        IrLaw() => d.asDefinition,
        _ => null,
      };
      if (definition == null) continue;
      final name = KName.parse(LeanNames.declaration(d.ref));
      try {
        final (type, value) = elaborator.definition(definition, name);
        kernel.add(
          DefinitionDecl(
            name,
            const [],
            type,
            value,
            nativeHints(value, snapshot.env),
          ),
        );
        elaborator.constants[d.ref] = name;
        prover.projectDefinitions.add(name);
        if (definition.recursive) prover.recursiveDefinitions.add(name);
      } on NativeUnsupported catch (e) {
        // Theorems mentioning it are then outside the fragment, with this
        // reason.
        elaborator.failures[d.ref] = e.reason;
      } on KernelError catch (e) {
        // Same: the compilation is untrusted, and did not check.
        elaborator.failures[d.ref] = 'its compilation did not check ($e)';
      }
    }
    final moduleHash = moduleTextHash(o.text);
    // The module's mutual groups' case proofs, shared by its theorems.
    final mutualCases = <String, Object>{};
    for (final a in o.audits) {
      final watch = Stopwatch()..start();
      final hitsBefore = cache?.hits ?? 0;
      final reason = _proveOne(
        a,
        elaborator,
        prover,
        kernel,
        proved,
        explanations,
        cache: cache,
        moduleHash: moduleHash,
        explain: explain,
        mutualCases: mutualCases,
      );
      // The prover's time only: an answer from the cache took none of it,
      // and would rank the costly proofs as the cheapest.
      if ((cache?.hits ?? 0) == hitsBefore) {
        timings[a.leanName] = watch.elapsedMilliseconds;
      }
      if (reason == null) {
        proved.add(a.leanName);
        ids[a.leanName] = a.obligation.id;
      } else {
        unproved[a.leanName] = reason;
      }
    }
  }

  cache?.save();
  final dir = Directory(certificateDir)..createSync(recursive: true);
  final roots = [for (final n in proved) KName.parse(n)];
  File(p.join(dir.path, certificateFile)).writeAsStringSync(
    '${writeCertificate(_certifiedDecls(snapshot.env, roots), roots).join('\n')}\n',
  );
  final manifest = CertificateManifest(
    toolchain: LeanToolchain.identity,
    modules: {
      for (final o in outputs)
        if (o.proofLangModule.isNotEmpty) o.leanModule: moduleTextHash(o.text),
    },
    obligations: ids,
    unproved: unproved,
  );
  File(p.join(dir.path, manifestFile)).writeAsStringSync(
    '${const JsonEncoder.withIndent('  ').convert(manifest.toJson())}\n',
  );
  File(p.join(dir.path, searchScriptsFile)).writeAsStringSync(
    const JsonEncoder.withIndent('  ').convert({
      'version': 1,
      'toolchain': LeanToolchain.identity,
      'scripts': scriptsUsed,
    }),
  );
  return NativeBuildResult(
    proved,
    unproved,
    explanations: explanations,
    timings: timings,
    cacheHits: cache?.hits ?? 0,
    cacheMisses: cache?.misses ?? 0,
  );
}

/// The declarations of [env] a certificate of [roots] must carry: their
/// closure, proofs included ([meaningClosure] with `proofs`), in [env]'s
/// order (each after what it refers to). Not the whole snapshot: the
/// `Init` one has 2700 declarations, and a project's proofs use a part of
/// them. (Over ℝ the part is most of the Mathlib snapshot: `Real` alone, as
/// Cauchy sequences, brings 5500.) The quotient's declarations go
/// together, as the kernel adds them. For [buildNative].
List<Decl> _certifiedDecls(KernelEnv env, List<KName> roots) {
  // Also the types the kernel gives literals (a `NatLit` is a `Nat`
  // without naming it) and the ones its built-in reductions produce.
  final builtIn = [
    for (final n in const ['Nat', 'String', 'Bool', 'Eq'])
      if (env[KName.parse(n)] != null) KName.parse(n),
  ];
  final needed = meaningClosure(env, [...roots, ...builtIn], proofs: true);
  final quotient = env.decls.any(
    (d) => d is QuotDecl && needed.contains(d.name),
  );
  return [
    for (final d in env.decls)
      if (needed.contains(d.name) || (quotient && d is QuotDecl)) d,
  ];
}

/// Compiles the project structure (or class) [d] natively, as Lean
/// declares it ([NativeElaborator.structure]: the type, `S.mk`, one
/// projection per field), and adds it to [kernel] with its recursor, for
/// [buildNative]. Its names are registered, so a field access `s.f`
/// elaborates to the projection `S.f`. A failure is recorded in the
/// elaborator's `failures`, so what mentions the structure says why.
void _addStructure(IrStructure d, NativeElaborator elaborator, Kernel kernel) {
  final name = KName.parse(LeanNames.declaration(d.ref));
  // A parent's fields are counted from its declaration.
  elaborator.structures[d.ref] = d;
  try {
    final (type, ctor, projections) = elaborator.structure(d, name);
    kernel.addInductiveBlock([type], [ctor]);
    final rec =
        kernel.generatedRecursor(name.str('rec'), [KName.parse('u')]) ??
        kernel.generatedRecursor(name.str('rec'), const []);
    if (rec != null) kernel.add(rec);
    for (final p in projections) {
      kernel.add(p);
    }
    elaborator.constants[d.ref] = name;
    elaborator.constants[ConstRef(d.ref.module, '${d.ref.name}.mk')] =
        ctor.name;
    for (final p in projections) {
      final field = p.name.toString().substring(name.toString().length + 1);
      elaborator.constants[ConstRef(d.ref.module, '${d.ref.name}.$field')] =
          p.name;
    }
  } on NativeUnsupported catch (e) {
    elaborator.failures[d.ref] = e.reason;
  } on KernelError catch (e) {
    elaborator.failures[d.ref] = 'its compilation did not check ($e)';
  }
}

/// Compiles the project inductive types [group] natively (one type, or a
/// `mutual` group) and adds them to [kernel] as one block, with the
/// recursor the kernel generates for each (eliminating into any sort,
/// level `u`, or into `Prop` only), for [buildNative]. A nested type's
/// `numNested` is the kernel's own count of its auxiliary types. A
/// failure is recorded in the elaborator's `failures`, and the group's
/// compiled names withdrawn, so what mentions its types is left to Lean
/// with the reason. Returns that reason (null when added); the native
/// tests compile their types through this too.
String? addNativeInductives(
  List<IrInductive> group,
  NativeElaborator elaborator,
  Kernel kernel,
) {
  final names = [
    for (final d in group) KName.parse(LeanNames.declaration(d.ref)),
  ];
  try {
    final (compiled, ctors) = elaborator.inductiveBlock(group, names);
    final nested = kernel.nestedTypeCount(compiled, ctors);
    final types = [
      for (final t in compiled)
        InductiveDecl(
          t.name,
          t.levelParams,
          t.type,
          numParams: t.numParams,
          numIndices: t.numIndices,
          all: t.all,
          ctors: t.ctors,
          isRec: t.isRec,
          isReflexive: t.isReflexive,
          numNested: nested,
        ),
    ];
    kernel.addInductiveBlock(types, ctors);
    for (final name in names) {
      // Into any sort (one universe `u`), or, for a proposition with
      // several constructors (`MyOr`), into `Prop` only (none).
      final rec =
          kernel.generatedRecursor(name.str('rec'), [KName.parse('u')]) ??
          kernel.generatedRecursor(name.str('rec'), const []);
      if (rec == null) throw KernelError('no recursor was generated');
      kernel.add(rec);
    }
    // A nested type's auxiliary recursors (since 0.56.0: `Rose.rec_1` at
    // `Seq Rose`), what a match on the nested occurrence compiles to.
    for (var i = 1; i <= nested; i++) {
      final name = names.first.str('rec_$i');
      final rec =
          kernel.generatedRecursor(name, [KName.parse('u')]) ??
          kernel.generatedRecursor(name, const []);
      if (rec == null) throw KernelError('no recursor $name was generated');
      kernel.add(rec);
    }
    return null;
  } on NativeUnsupported catch (e) {
    for (final d in group) {
      _withdraw(d, elaborator, e.reason);
    }
    return e.reason;
  } on KernelError catch (e) {
    final reason = 'its compilation did not check ($e)';
    for (final d in group) {
      _withdraw(d, elaborator, reason);
    }
    return reason;
  }
}

/// Forgets the compiled names of the inductive type [d] (its type and
/// constructors), recording [reason] for it, for [_addInductive].
void _withdraw(IrInductive d, NativeElaborator elaborator, String reason) {
  elaborator.constants.remove(d.ref);
  elaborator.inductives.remove(d.ref);
  for (final c in d.constructors) {
    final ref = ConstRef(d.ref.module, '${d.ref.name}.${c.name}');
    elaborator.constants.remove(ref);
    // A statement that meets a constructor first says why too.
    elaborator.failures[ref] =
        'its type ${d.ref.qualified} is not compiled '
        'natively: $reason';
  }
  elaborator.failures[d.ref] = reason;
}

/// Proves one obligation natively and adds its theorem to [kernel]; null
/// on success, else why it needs Lean.
///
/// With a [cache] (since 0.47.0): its proof, when the kernel accepts it
/// for the statement as elaborated now, instead of the prover; or its
/// verdict that the obligation needs Lean (not with [explain], which
/// wants what the prover tries). Either way the result is recorded in it
/// for the next build. [moduleHash] is the obligation's module's text
/// hash, part of the key.
String? _proveOne(
  AuditTarget a,
  NativeElaborator elaborator,
  NativeProver prover,
  Kernel kernel,
  List<String> proved,
  Map<String, List<String>> explanations, {
  NativeProofCache? cache,
  String moduleHash = '',
  bool explain = false,
  Map<String, Object>? mutualCases,
}) {
  // Theorems and instance laws alike: a law's obligation is its statement
  // at the instance's fields.
  if (a.plan is SorryPlan) return 'no proof given';
  final Expr statement;
  try {
    statement = elaborator.statement(a.obligation.context, a.obligation.goal);
  } on NativeUnsupported catch (e) {
    return 'outside the native fragment ($e)';
  }
  // The elaborator assumes ℕ for relations (`=`, `≤`, …); at another type
  // (`p = p` for a `Prop` p) the statement is ill-typed. That is a gap in
  // the fragment, not a bad proof, so say so before proving.
  try {
    final sort = TypeChecker(kernel.env)
        .whnf(TypeChecker(kernel.env).infer(statement));
    if (sort is! Sort) throw KernelError('not a proposition');
  } on KernelError {
    return 'outside the native fragment (its statement does not elaborate '
        'at ℕ)';
  }
  final key = cache?.key(a.leanName, moduleHash, statement);
  if (cache != null && key != null) {
    final cached = cache.proof(key);
    if (cached != null) {
      try {
        kernel.add(
          TheoremDecl(KName.parse(a.leanName), const [], statement, cached),
        );
        cache.hits++;
        cache.putProof(key, cached);
        return null;
      } on KernelError {
        // Stale: proved again below.
      } on StackOverflowError {
        // Same.
      }
    } else if (!explain) {
      final reason = cache.unproved(key);
      if (reason != null) {
        cache.hits++;
        cache.putUnproved(key, reason);
        return reason;
      }
    }
    cache.misses++;
  }
  // The verdict below, recorded in the cache.
  String? failed(String reason) {
    if (key != null) cache?.putUnproved(key, reason);
    return reason;
  }

  // The plan (strategy, `by:` block, citation, claims, calculation), each
  // part proved natively ([NativePlanProver]).
  final Expr proof;
  try {
    proof = NativePlanProver(
      elaborator: elaborator,
      prover: prover,
      env: kernel.env,
      proved: proved,
      leanName: a.leanName,
      mutualCasesCache: mutualCases,
    ).prove(a.plan, a.obligation.context, a.obligation.goal);
  } on NotNative catch (e) {
    // At the step it failed at (since 0.37.0); what was tried there, with
    // `--explain`, apart: the manifest's reason does not depend on it.
    if (e.explanation.isNotEmpty) explanations[a.leanName] = e.explanation;
    return failed(e.located);
  } on KernelError catch (e) {
    return failed('its native proof did not assemble ($e)');
  }
  try {
    kernel.add(
      TheoremDecl(KName.parse(a.leanName), const [], statement, proof),
    );
  } on KernelError catch (e) {
    // The prover is untrusted: its proof failed the kernel.
    return failed('the native proof was rejected by the kernel ($e)');
  } on StackOverflowError {
    // The kernel evaluates by recursion; too deep is not checked.
    return failed('the native proof was too deep for the kernel to check');
  }
  if (key != null) cache?.putProof(key, proof);
  return null;
}
