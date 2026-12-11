// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// The checker's numerals under Lean's `Nat.succ` and `Fin.succ` (0.107.0),
/// as Lean's unifier evaluates them: `Fin (Nat.succ (Nat.succ 0))` is
/// `Fin 2` (`Mathlib.Logic.Equiv.Fin.Basic`'s `![a, b]`).
void main() {
  // `Nat.succ`, `Fin` and `Fin.succ`, as an import declares them.
  const externs = '''
extern NatSucc(n ∈ ℕ) → ℕ = Nat.succ
extern Fin(n ∈ ℕ) → Type = Fin
extern FinSucc({n ∈ ℕ}, i: Fin(n)) → Fin(n + 1) = Fin.succ
''';

  group('Nat.succ of a numeral is its value', () {
    test('against a numeral', () {
      expectClean(
        compileOne('''
$externs
theorem t(α: Type, f: (x: Fin(NatSucc(NatSucc(0)))) → α, k: (g: (x: Fin(2)) → α) → ℕ): k(f) = 0
'''),
      );
    });

    test('not another value', () {
      expect(
        errorCodes(
          compileOne('''
$externs
theorem t(α: Type, f: (x: Fin(NatSucc(0))) → α, k: (g: (x: Fin(2)) → α) → ℕ): k(f) = 0
'''),
        ),
        contains('PL3001'),
      );
    });

    test('Nat.succ of an unknown against a numeral solves it', () {
      // `?n.succ =?= 3`: `?n := 2`, then `Fin(?n)` is `Fin(2)`.
      expectClean(
        compileOne('''
$externs
extern Last({n ∈ ℕ}, x: Fin(NatSucc(n)), y: Fin(n)) → ℕ = Last
theorem t(x: Fin(3), y: Fin(2)): Last(x, y) = Last(x, y)
'''),
      );
      expect(
        errorCodes(
          compileOne('''
$externs
extern Last({n ∈ ℕ}, x: Fin(NatSucc(n)), y: Fin(n)) → ℕ = Last
theorem t(x: Fin(3), y: Fin(1)): Last(x, y) = Last(x, y)
'''),
        ),
        contains('PL3001'),
      );
    });
  });

  group('numerals at Fin types', () {
    /// `k(b)`, `b: β([given])` passed where `β([expected])` is.
    String passed(String given, String expected) =>
        '''
$externs
theorem t(β: (x: Fin(2)) → Type, b: β($given), k: (c: β($expected)) → ℕ): k(b) = 0
''';

    test('one value at types that unify', () {
      expectClean(compileOne(passed('(1: Fin(2))', '(1: Fin(1 + 1))')));
    });

    test('Fin.succ of a numeral is the next one', () {
      expectClean(compileOne(passed('(1: Fin(2))', 'FinSucc((0: Fin(1)))')));
      expect(
        errorCodes(compileOne(passed('(0: Fin(2))', 'FinSucc((0: Fin(1)))'))),
        contains('PL3001'),
      );
    });
  });
}
