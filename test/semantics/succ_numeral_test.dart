// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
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

  test('Nat.succ of an unknown against Nat.succ meets it part by part '
      '(0.110.0)', () {
    // `Nat.succ(?n)` against `Nat.succ(Nat.succ(0))`: `?n := Nat.succ(0)`,
    // Lean's solution, not the numeral `1` from the value (which hashed
    // otherwise: `Fin.preimage_apply_01_prod'`).
    final c = compileOne('''
$externs
extern Last({n ∈ ℕ}, x: Fin(NatSucc(n))) → ℕ = Last
theorem t(x: Fin(NatSucc(NatSucc(0)))): Last(x) = Last(x)
''');
    expectClean(c);
    final t = declNamed(c, 'M', 't') as IrTheorem;
    final printed = const IrPrinter().term(t.statement);
    expect(printed, contains('Last(NatSucc(0)'));
    expect(printed, isNot(contains('Last(1')));
  });

  test('Nat.succ numerals still meet a sum, and another Nat.succ extern', () {
    // `Fin(Nat.succ(Nat.succ(0)))` where `Fin(?n + 1)` is expected: `?n :=
    // 1`, by value.
    expectClean(
      compileOne('''
$externs
extern Init({n ∈ ℕ}, x: Fin(n + 1)) → ℕ = Init
theorem t(x: Fin(NatSucc(NatSucc(0)))): Init(x) = Init(x)
'''),
    );
    // A second extern naming Lean's `Nat.succ`: its arguments meet the
    // first one's, part by part.
    expectClean(
      compileOne('''
$externs
extern NatSuccB(n ∈ ℕ) → ℕ = Nat.succ
extern Last({n ∈ ℕ}, x: Fin(NatSuccB(n))) → ℕ = Last
theorem t(x: Fin(NatSucc(NatSucc(0)))): Last(x) = Last(x)
'''),
    );
  });

  test("a numeral in Lean's own form is its value (0.145.0)", () {
    // `@OfNat.ofNat ℕ 0 (instOfNatNat 0) + 1`, as the type of the instance
    // `NeZero (0 + 1)` has it, is 1. At another instance it is unknown.
    String at(String instance, String expected) =>
        '''
$externs
extern class OfNat(α: Type, n ∈ ℕ) → Type = OfNat from Init.Prelude
extern OfNatOfNat({α: Type}, n ∈ ℕ, self: OfNat(α, n)) → α = OfNat.ofNat from Init.Prelude
extern instOfNatNat(n ∈ ℕ) → OfNat(ℕ, n) = instOfNatNat from Init.Prelude
extern other(n ∈ ℕ) → OfNat(ℕ, n) = other from Foo
theorem t(x: Fin(OfNatOfNat(0){$instance(0)} + 1), k: (y: Fin($expected)) → ℕ): k(x) = 0
''';
    expectClean(compileOne(at('instOfNatNat', '1')));
    for (final wrong in [at('instOfNatNat', '2'), at('other', '1')]) {
      expect(errorCodes(compileOne(wrong)), contains('PL3001'));
    }
  });

  test("Lean's own form of a numeral at a Fin type is it (0.147.0)", () {
    // `@OfNat.ofNat (Fin (n + 1)) 0 Fin.instOfNat`, as an import states it.
    String at(String instance, String expected) =>
        '''
$externs
extern class NeZero(n ∈ ℕ) → Prop = NeZero from Init.Prelude
extern class OfNat(α: Type, n ∈ ℕ) → Type = OfNat from Init.Prelude
extern OfNatOfNat({α: Type}, n ∈ ℕ, self: OfNat(α, n)) → α = OfNat.ofNat from Init.Prelude
extern FinOfNat({n ∈ ℕ}, a: NeZero(n), {i ∈ ℕ}) → OfNat(Fin(n), i) = Fin.instOfNat from Init.Prelude
extern Other({n ∈ ℕ}, a: NeZero(n), {i ∈ ℕ}) → OfNat(Fin(n), i) = Foo.other from Foo
theorem t(n: ℕ, z: NeZero(n + 1), β: (x: Fin(n + 1)) → Type, b: β(OfNatOfNat(0){$instance{z, n := n + 1, i := 0}}), k: (c: β(($expected: Fin(n + 1)))) → ℕ): k(b) = 0
''';
    expectClean(compileOne(at('FinOfNat', '0')));
    for (final wrong in [at('FinOfNat', '1'), at('Other', '0')]) {
      expect(errorCodes(compileOne(wrong)), contains('PL3001'));
    }
  });

  group('a successor of what is no numeral (0.147.0)', () {
    /// `k(x)`, `x: Fin([given])` passed where `Fin([expected])` is.
    String passed(String given, String expected) =>
        '''
$externs
theorem t(n: ℕ, m: ℕ, x: Fin($given), k: (y: Fin($expected)) → ℕ): k(x) = 0
''';

    test('is the number plus one', () {
      for (final (given, expected) in [
        ('n + 1', 'NatSucc(n)'),
        ('NatSucc(n)', 'n + 1'),
        ('NatSucc(n + 1)', 'NatSucc(n) + 1'),
        ('n + 2', 'NatSucc(NatSucc(n))'),
      ]) {
        expectClean(compileOne(passed(given, expected)));
      }
    });

    test('less one is the number', () {
      for (final (given, expected) in [
        ('n', 'NatSucc(n) - 1'),
        ('n + 1 - 1', 'n'),
        ('0', '1 - 1'),
        ('0', '1 - 2'),
      ]) {
        expectClean(compileOne(passed(given, expected)));
      }
    });

    test('and not another', () {
      for (final (given, expected) in [
        ('m + 1', 'NatSucc(n)'),
        ('n + 2', 'NatSucc(n)'),
        ('n', 'NatSucc(n) - 2'),
        // ℕ's subtraction stops at 0: `n - 1 + 1` is not `n`.
        ('n - 1 + 1', 'n'),
        ('1', '2 - 2'),
      ]) {
        expect(
          errorCodes(compileOne(passed(given, expected))),
          contains('PL3001'),
          reason: '$given against $expected',
        );
      }
    });
  });

  group('a < b at ℕ is a + 1 ≤ b (0.147.0)', () {
    String given(String type, String order) =>
        'theorem t(α: Type, o: LinearOrder(α), i: $type, n: $type, '
        'h: i < n, k: (g: $order) → ℕ): k(h) = 0\n';

    test('as Lean defines it', () {
      expectClean(compileOne(given('ℕ', 'i + 1 ≤ n')));
      expect(
        errorCodes(compileOne(given('ℕ', 'i + 2 ≤ n'))),
        contains('PL3001'),
      );
    });

    test('and at no other type', () {
      expect(
        errorCodes(compileOne(given('ℤ', 'i + 1 ≤ n'))),
        contains('PL3001'),
      );
    });
  });

  group('a ≠ b is ¬a = b (0.147.0)', () {
    String given(String negation) =>
        'theorem t(α: Type, a: α, b: α, c: α, P: (q: Prop) → Type, '
        'h: P(a ≠ b), k: (g: P($negation)) → ℕ): k(h) = 0\n';

    test('under a type family too', () {
      expectClean(compileOne(given('¬a = b')));
    });

    test('of the same two', () {
      expect(errorCodes(compileOne(given('¬a = c'))), contains('PL3001'));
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
