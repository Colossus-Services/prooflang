// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// One instance written in two ways (since 0.162.0): projected from a local
/// instance by two ways up its class's parents, and an operator of arithmetic
/// at it against the plain operator.
void main() {
  // A ring's classes as an import declares Mathlib's, by Lean name.
  const classes = '''
extern class Semiring(α: Type(u)) → Type(u) = Semiring
extern class AddMonoid2(α: Type(u)) → Type(u) = AddZeroClass
extern class MulZero(α: Type(u)) → Type(u) = MulZeroClass
extern class Zero(α: Type(u)) → Type(u) = Zero
extern class Mul(α: Type(u)) → Type(u) = Mul
extern class HMul(α: Type(u), β: Type(u), γ: Type(u)) → Type(u) = HMul
extern SemiringToAdd({α: Type(u)}, self: Semiring(α)) → AddMonoid2(α) = Semiring.toAddZeroClass
extern SemiringToMulZero({α: Type(u)}, self: Semiring(α)) → MulZero(α) = Semiring.toMulZeroClass
extern AddToZero({α: Type(u)}, self: AddMonoid2(α)) → Zero(α) = AddZeroClass.toZero
extern MulToZero({α: Type(u)}, self: MulZero(α)) → Zero(α) = MulZeroClass.toZero
extern OtherZero({α: Type(u)}, self: Semiring(α)) → Zero(α) = Foo.otherZero
extern SemiringToMul({α: Type(u)}, self: Semiring(α)) → Mul(α) = Semiring.toMul
extern OtherMul({α: Type(u)}, self: Semiring(α)) → Mul(α) = Foo.otherMul
extern instHMul({α: Type(u)}, self: Mul(α)) → HMul(α, α, α) = instHMul
extern HMulHMul({α: Type(u)}, {β: Type(u)}, {γ: Type(u)}, self: HMul(α, β, γ), a: α, b: β) → γ = HMul.hMul
extern Pointed(α: Type(u), z: Zero(α)) → Type(u) = Pointed
''';

  /// `h: given` passed where [expected] is, under [locals].
  String passed(String locals, String given, String expected) =>
      '''
$classes
theorem t($locals, h: $given, k: (m: $expected) → ℕ): k(h) = 0
''';

  void accepted(String source) => expectClean(compileOne(source));
  void refused(String source) =>
      expect(errorCodes(compileOne(source)), contains('PL3001'));

  group('two ways up from one instance', () {
    const one = 'α: Type, s: Semiring(α)';
    const byAdd = 'Pointed(α){AddToZero{SemiringToAdd{s}}}';
    const byMul = 'Pointed(α){MulToZero{SemiringToMulZero{s}}}';

    test('give one instance', () {
      accepted(passed(one, byAdd, byMul));
      accepted(passed(one, byMul, byAdd));
    });

    test('not from two instances', () {
      refused(
        passed(
          'α: Type, s: Semiring(α), r: Semiring(α)',
          byAdd,
          'Pointed(α){MulToZero{SemiringToMulZero{r}}}',
        ),
      );
    });

    test('not by a constant that is no parent of its class', () {
      refused(passed(one, byAdd, 'Pointed(α){OtherZero{s}}'));
    });

    test('from one of a family, at the same index', () {
      const family =
          'ι: Type, M: ι → Type, s: (i: ι) → Semiring(M(i)), i: ι, j: ι';
      const add = 'Pointed(M(i)){AddToZero{SemiringToAdd{s(i)}}}';
      accepted(
        passed(
          family,
          add,
          'Pointed(M(i)){MulToZero{SemiringToMulZero{s(i)}}}',
        ),
      );
      refused(
        passed(
          family,
          add,
          'Pointed(M(j)){MulToZero{SemiringToMulZero{s(j)}}}',
        ),
      );
    });

    test('not from a structure that is no class, whose toX may convert', () {
      String from(String kind) =>
          '''
extern class Zero(α: Type(u)) → Type(u) = Zero
extern $kind Bundle(α: Type(u)) → Type(u) = Bundle
extern BundleToLeft({α: Type(u)}, self: Bundle(α)) → Zero(α) = Bundle.toLeft
extern BundleToRight({α: Type(u)}, self: Bundle(α)) → Zero(α) = Bundle.toRight
extern Pointed(α: Type(u), z: Zero(α)) → Type(u) = Pointed
theorem t(α: Type, s: Bundle(α), h: Pointed(α){BundleToLeft(s)}, k: (m: Pointed(α){BundleToRight(s)}) → ℕ): k(h) = 0
''';
      refused(from(''));
    });
  });

  group('a product at an instance', () {
    const one = 'α: Type, s: Semiring(α), P: α → Type, a: α, b: α';
    const form = 'P(HMulHMul{instHMul{SemiringToMul{s}}}(a, b))';

    test('meets the plain one, both ways', () {
      accepted(passed(one, form, 'P(a * b)'));
      accepted(passed(one, 'P(a * b)', form));
    });

    test('not with its factors exchanged, nor a sum', () {
      refused(passed(one, form, 'P(b * a)'));
      refused(passed(one, form, 'P(a + b)'));
    });

    test('not at an instance search may not find', () {
      refused(
        passed(one, 'P(HMulHMul{instHMul{OtherMul{s}}}(a, b))', 'P(a * b)'),
      );
    });

    test('not while another local instance may provide the operator', () {
      refused(passed('$one, r: Ring(α)', form, 'P(a * b)'));
      refused(passed('$one, r: Semiring(α)', form, 'P(a * b)'));
    });
  });

  test("Lean's own form of a numeral, inside a statement", () {
    String stated(String given) =>
        '''
extern class OfNat(α: Type, n ∈ ℕ) → Type = OfNat from Init.Prelude
extern OfNatOfNat({α: Type}, n ∈ ℕ, self: OfNat(α, n)) → α = OfNat.ofNat from Init.Prelude
extern instOfNatNat(n ∈ ℕ) → OfNat(ℕ, n) = instOfNatNat from Init.Prelude
theorem t(n: ℕ, P: ℕ → Type, h: P($given)): (h: P(n + OfNatOfNat(1){instOfNatNat(1)})) = h
''';
    accepted(stated('n + 1'));
    refused(stated('n + 2'));
  });
}
