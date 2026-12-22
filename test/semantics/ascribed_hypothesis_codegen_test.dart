// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// A hypothesis the generated Lean ascribes its type has parentheses of its
/// own before an arrow (since 0.128.0): Lean reads `(Rel a b : Prop) → q` as
/// the binders `∀ Rel a b : Prop, q`, which drops the hypothesis.
/// `test/lean/ascribed_hypothesis_test.dart` checks it with Lean.
void main() {
  /// The Lean generated for loose module `M` of [source], which must
  /// compile cleanly.
  String leanOf(String source) {
    final c = compileOne(source);
    expectClean(c);
    final env = c.environment;
    return LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
  }

  // `π` is fixed by no explicit argument of a dependent family, so the
  // generated Lean ascribes the application, as Mathlib's `StrongLT` is.
  const rel =
      'extern Rel({ι: Type}, {π: ι → Type}, a: (i: ι) → π(i), '
      'b: (i: ι) → π(i)) → Prop = Foo.Rel from Foo.Bar\n\n';
  const params = 'ι: Type, π: ι → Type, a: (i: ι) → π(i), b: (i: ι) → π(i)';

  test('as the hypothesis of an implication', () {
    final lean = leanOf('${rel}theorem t($params): Rel(a, b) → a = b\n');
    expect(lean, contains('((Foo.Rel a b : Prop)) → (a = b)'));
  });

  test('as each hypothesis of several', () {
    final lean = leanOf(
      '${rel}theorem t($params): Rel(a, b) → Rel(b, a) → a = b\n',
    );
    expect(lean, contains('((Foo.Rel a b : Prop)) → '));
    expect(lean, contains('((Foo.Rel b a : Prop)) → '));
  });

  test('under a quantifier', () {
    final lean = leanOf(
      '${rel}theorem t(ι: Type, π: ι → Type, a: (i: ι) → π(i)): '
      '∀ b: (i: ι) → π(i): Rel(a, b) → a = b\n',
    );
    expect(lean, contains('((Foo.Rel a b : Prop)) → (a = b)'));
  });

  test('not where no arrow follows', () {
    final lean = leanOf(
      '${rel}theorem t($params): a = b → Rel(a, b) ∧ Rel(b, a)\n',
    );
    expect(lean, contains('(Foo.Rel a b : Prop) ∧ (Foo.Rel b a : Prop)'));
    expect(lean, isNot(contains('((Foo.Rel a b : Prop))')));
  });
}
