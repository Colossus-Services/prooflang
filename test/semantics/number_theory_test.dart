// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// The NumberTheory prelude: Prime, Coprime, ModEq, totient (φ), divisors,
/// factorial — Mathlib's own definitions.
void main() {
  test('the entries elaborate with their types', () {
    expectClean(
      compileOne(
        'theorem t(n, a, b, p ∈ ℕ, hp: Prime(p), hc: Coprime(a, b)): '
        'ModEq(n, a, b) ∨ φ(n) ≤ factorial(n) ∨ card(divisors(n)) = 0\n',
      ),
    );
  });

  test('φ and totient are one constant', () {
    expect(
      hashOf('theorem t(n ∈ ℕ): φ(n) ≥ 0', 't'),
      hashOf('theorem t(n ∈ ℕ): totient(n) ≥ 0', 't'),
    );
  });

  test('a user definition of the same name shadows the prelude', () {
    final c = compileOne(
      'definition Prime(p ∈ ℕ) → Prop: p ≥ 2\n'
      'theorem t: Prime(2)\n',
    );
    expectClean(c);
    final t = declNamed(c, 'M', 't') as IrTheorem;
    final (head, _) = appSpine(t.statement);
    expect((head as IrConst).ref, const ConstRef('M', 'Prime'));
  });

  test('an extern naming the same Lean constant is the std constant', () {
    expect(
      hashOf(
        'extern NatPrime(p ∈ ℕ) → Prop = Nat.Prime\n'
            'theorem t: NatPrime(2)',
        't',
      ),
      hashOf('theorem t: Prime(2)', 't'),
    );
  });

  test('an extern with a different type keeps its own identity', () {
    expect(
      hashOf(
        'extern WeirdPrime(p ∈ ℕ, q ∈ ℕ) → Prop = Nat.Prime\n'
            'theorem t: WeirdPrime(2, 3)',
        't',
      ),
      isNot(hashOf('theorem t: Prime(2)', 't')),
    );
  });
}
