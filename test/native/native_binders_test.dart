// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:io';

import 'package:prooflang/src/ir/ir_decl.dart';
import 'package:prooflang/src/kernel/kernel_certificate.dart';
import 'package:prooflang/src/kernel/kernel_expr.dart';
import 'package:prooflang/src/kernel/kernel_name.dart';
import 'package:prooflang/src/lean/lean_names.dart';
import 'package:prooflang/src/native/native_elaborator.dart';
import 'package:test/test.dart';

import '../semantics/support.dart';

/// A `∀` with an implicit or strict-implicit binder (since 0.77.0) compiles
/// natively to a Π with that binder information, as the generated Lean
/// states it: kernel digests include it, so a definition over one links to
/// Lean's by digest.
void main() {
  test('∀ {a}: and ∀ ⦃a⦄: keep their binder information', () {
    final env = checkCertificate(
      File('lib/src/native/init_snapshot.plcert').readAsLinesSync(),
    ).env;
    final c = compileOne('''
definition Mono(f: ℕ → ℕ) → Prop: ∀ {a, b: ℕ}: a ≤ b → f(a) ≤ f(b)
definition Strict(f: ℕ → ℕ) → Prop: ∀ ⦃a: ℕ⦄: f(a) = f(a)
definition Plain(f: ℕ → ℕ) → Prop: ∀ a: ℕ: f(a) = f(a)
''');
    expectClean(c);
    final elaborator = NativeElaborator(null, env);
    BinderInfo infoOf(String name) {
      final d = moduleNamed(
        c,
        'M',
      ).decls.whereType<IrDefinition>().singleWhere((d) => d.ref.name == name);
      final (_, value) = elaborator.definition(
        d,
        KName.parse(LeanNames.declaration(d.ref)),
      );
      // `fun f => ∀ …`: the λ's body is the Π.
      return ((value as Lam).body as Pi).info;
    }

    expect(infoOf('Mono'), BinderInfo.implicit);
    expect(infoOf('Strict'), BinderInfo.strictImplicit);
    expect(infoOf('Plain'), BinderInfo.defaultInfo);
  });
}
