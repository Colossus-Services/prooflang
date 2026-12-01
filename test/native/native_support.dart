// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:io';

import 'package:prooflang/src/ir/ir_decl.dart';
import 'package:prooflang/src/kernel/kernel_certificate.dart';
import 'package:prooflang/src/kernel/kernel_check.dart';
import 'package:prooflang/src/kernel/kernel_env.dart' as k;
import 'package:prooflang/src/kernel/kernel_expr.dart' as k;
import 'package:prooflang/src/kernel/kernel_name.dart';
import 'package:prooflang/src/lean/lean_names.dart';
import 'package:prooflang/src/native/native_build.dart';
import 'package:prooflang/src/native/native_elaborator.dart';
import 'package:prooflang/src/native/native_prover.dart';
import 'package:test/test.dart';

import '../semantics/support.dart';

/// A module `M` compiled natively into a fresh copy of a snapshot, as
/// `build --native` compiles one: its inductive types and definitions
/// added to the [kernel], its theorems' statements elaborated. Shared by
/// the native tests (`native_test.dart`, `native_tactics_test.dart`).
final class NativeModule {
  final k.KernelEnv env;
  final Kernel kernel;
  final NativeProver prover;
  final NativeElaborator elaborator;

  /// Theorem name → its statement (a kernel term) and the number of its
  /// context entries (the parameters a `by:` block starts with).
  final Map<String, (k.Expr, int)> statements;

  NativeModule._(
    this.env,
    this.kernel,
    this.prover,
    this.elaborator,
    this.statements,
  );

  /// Compiles [source] (`module M` is prepended by the test support) over
  /// the `Init` snapshot, or with [mathlib] the Mathlib one (ℝ, sets). A
  /// fresh copy each time: constructor names come from the source, so
  /// tests must not share one.
  factory NativeModule(String source, {bool mathlib = false}) {
    final env = checkCertificate(
      mathlib
          ? loadMathlibSnapshot()
          : File('lib/src/native/init_snapshot.plcert').readAsLinesSync(),
    ).env;
    final kernel = Kernel(env);
    final prover = NativeProver(env);
    final elaborator = NativeElaborator(null, env);
    final c = compileOne(source);
    expectClean(c);
    final m = moduleNamed(c, 'M');
    for (final d in m.decls) {
      final name = KName.parse(LeanNames.declaration(d.ref));
      if (d is IrInductive) {
        // As the native build adds them: a mutual group once, together.
        final group = NativeElaborator.mutualGroupOf(m.decls, d);
        if (!identical(group.first, d)) continue;
        final failure = addNativeInductives(group, elaborator, kernel);
        if (failure != null) fail('${d.ref.name}: $failure');
        prover.projectInductives.addAll(elaborator.inductiveNames);
      } else if (d is IrDefinition) {
        final (type, value) = elaborator.definition(d, name);
        kernel.add(
          k.DefinitionDecl(
            name,
            const [],
            type,
            value,
            nativeHints(value, env),
          ),
        );
        elaborator.constants[d.ref] = name;
        prover.projectDefinitions.add(name);
        if (d.recursive) prover.recursiveDefinitions.add(name);
      }
    }
    return NativeModule._(env, kernel, prover, elaborator, {
      for (final o in m.obligations)
        (o.origin as TheoremOrigin).theorem.name: (
          elaborator.statement(o.context, o.goal),
          o.context.length,
        ),
    });
  }

  var _counter = 0;

  /// Adds [proof] of [statement] to the kernel, which checks it: whether
  /// it is accepted.
  bool accepts(k.Expr statement, k.Expr proof) {
    try {
      kernel.add(
        k.TheoremDecl(
          KName.parse('native_check_${_counter++}'),
          const [],
          statement,
          proof,
        ),
      );
      return true;
    } on k.KernelError {
      return false;
    }
  }
}
