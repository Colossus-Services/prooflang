// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// An imported extern given a family implicit as a λ is written in `@`
/// form, every argument by position (since 0.105.0): Lean recovers no
/// family from the expected type (`Fin.insertNth`'s `α := fun _ => Option
/// (Fin n)` in `finSuccEquiv'`'s proofs).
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

  const ins = 'extern Ins({α: (x: ℕ) → Type}, i: ℕ, v: α(i)) → α(i) = Foo.ins';

  test('an imported extern, with explicit arguments too', () {
    final lean = leanOf(
      '$ins from Foo.Bar\n'
      '\n'
      'theorem t: Ins{α := (λ x: ℕ ↦ ℕ)}(0, 3) = 3\n',
    );
    expect(lean, contains('@Foo.ins (fun'));
  });

  test('a definition of the project, its family inferred (0.139.0)', () {
    // `Fin.insertNth_rev`, whose `insertNth i a f (rev j)` Mathlib gives its
    // `(α := fun _ ↦ α)`: applied past the family's own argument, Lean does
    // not find it from the expected type.
    final lean = leanOf(
      'definition pick({α: (x: ℕ) → Type}, i: ℕ, f: (j: ℕ) → α(j), j: ℕ) '
      '→ α(j): f(j)\n'
      '\n'
      'theorem t(g: (j: ℕ) → ℕ, j: ℕ): (pick(0, g, j + 1): ℕ) = g(j + 1)\n',
    );
    expect(lean, contains('@M.pick (fun'));
  });

  test('not a hand-written extern, whose binders need not be Lean\'s', () {
    final lean = leanOf(
      '$ins\n'
      '\n'
      'theorem t: Ins{α := (λ x: ℕ ↦ ℕ)}(0, 3) = 3\n',
    );
    // Its application is ascribed instead (the `example` checking its
    // signature has its own `@` form).
    expect(lean, contains('(Foo.ins 0 3 : ℕ) = 3'));
    expect(lean, isNot(contains('@Foo.ins (fun')));
  });
}
