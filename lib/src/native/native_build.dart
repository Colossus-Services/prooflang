// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';
import 'dart:isolate';

import 'package:path/path.dart' as p;

import '../ir/ir_decl.dart';
import '../kernel/kernel_certificate.dart';
import '../kernel/kernel_check.dart';
import '../kernel/kernel_env.dart';
import '../kernel/kernel_expr.dart';
import '../kernel/kernel_name.dart';
import '../kernel/kernel_writer.dart';
import '../lean/certificate_export.dart';
import '../lean/lean_codegen.dart';
import '../lean/lean_names.dart';
import '../lean/toolchain.dart';
import '../proof/proof_planner.dart';
import 'native_elaborator.dart';
import 'native_prover.dart';

/// What `build --native` did: per obligation (by Lean name), proved
/// natively, or why not (it then needs Lean).
final class NativeBuildResult {
  final List<String> proved;
  final Map<String, String> unproved;

  NativeBuildResult(this.proved, this.unproved);
}

/// The `Init` snapshot native proofs are checked against
/// (`lib/src/native/init_snapshot.plcert`, a certificate exported from
/// Lean once, proofs included, and re-checked by the kernel every time: it
/// needs no trust).
List<String> loadInitSnapshot() {
  final uri = Isolate.resolvePackageUriSync(
    Uri.parse('package:prooflang/src/native/init_snapshot.plcert'),
  );
  if (uri == null) throw StateError('cannot locate the native snapshot');
  return File.fromUri(uri).readAsLinesSync();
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
}) {
  final snapshot = checkCertificate(loadInitSnapshot());
  final kernel = Kernel(snapshot.env);
  final prover = NativeProver(snapshot.env);
  final elaborator = NativeElaborator();
  final proved = <String>[];
  final unproved = <String, String>{};
  final ids = <String, String>{};
  final byName = {for (final m in modules) m.name: m};

  for (final o in outputs) {
    // The module's definitions first (its theorems may mention them):
    // each one the fragment covers becomes a kernel definition.
    for (final d in byName[o.proofLangModule]?.decls ?? const <IrDecl>[]) {
      if (d is! IrDefinition) continue;
      final name = KName.parse(LeanNames.declaration(d.ref));
      try {
        final (type, value) = elaborator.definition(d, name);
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
      } on NativeUnsupported {
        // Theorems mentioning it are then outside the fragment.
      } on KernelError {
        // Same: the compilation is untrusted, and did not check.
      }
    }
    for (final a in o.audits) {
      final reason = _proveOne(a, elaborator, prover, kernel, proved);
      if (reason == null) {
        proved.add(a.leanName);
        ids[a.leanName] = a.obligation.id;
      } else {
        unproved[a.leanName] = reason;
      }
    }
  }

  final dir = Directory(certificateDir)..createSync(recursive: true);
  File(p.join(dir.path, certificateFile)).writeAsStringSync(
    '${writeCertificate(snapshot.env.decls.toList(), [for (final n in proved) KName.parse(n)]).join('\n')}\n',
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
  return NativeBuildResult(proved, unproved);
}

/// Proves one obligation natively and adds its theorem to [kernel]; null
/// on success, else why it needs Lean.
String? _proveOne(
  AuditTarget a,
  NativeElaborator elaborator,
  NativeProver prover,
  Kernel kernel,
  List<String> proved,
) {
  if (a.obligation.origin is! TheoremOrigin) {
    return 'instance laws are not proved natively yet';
  }
  final plan = a.plan;
  KName? cite;
  var induction = false;
  switch (plan) {
    case SorryPlan():
      return 'no proof given';
    case TacticPlan():
      return 'a `by:` block is Lean tactic text';
    case StepsPlan() || CalcPlan():
      return 'claims and calculations are not proved natively yet';
    case ReferencePlan(:final theorem):
      final name = LeanNames.declaration(theorem);
      if (!proved.contains(name)) {
        return 'it cites ${theorem.qualified}, which was not proved natively';
      }
      cite = KName.parse(name);
    case InductionPlan():
      induction = true;
    default:
      // `automatic`, `simplify`, `rewrite`, `search`: the native closers,
      // and induction as a last resort.
      induction = true;
  }
  final Expr statement;
  try {
    statement = elaborator.statement(a.obligation.context, a.obligation.goal);
  } on NativeUnsupported catch (e) {
    return 'outside the native fragment ($e)';
  }
  final proof = prover.prove(statement, cite: cite, induction: induction);
  if (proof == null) return 'no native proof found';
  try {
    kernel.add(
      TheoremDecl(KName.parse(a.leanName), const [], statement, proof),
    );
  } on KernelError catch (e) {
    // The prover is untrusted: its proof failed the kernel.
    return 'the native proof was rejected by the kernel ($e)';
  }
  return null;
}
