// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// `0`, `1` and `-a` as Lean's constants write them, in the unfolding of a
/// type over any `[Zero R] [One R] [Neg R]`, against the same written plainly
/// (since 0.151.0): `Quaternion R` is `QuaternionAlgebra R (-1) 0 (-1)`. Only
/// where the constants' instances are left to search, which finds one for
/// both.
void main() {
  const quaternions = '''
extern class ZeroOf(α: Type) → Type = Zero from Foo.Bar
extern class OneOf(α: Type) → Type = One from Foo.Bar
extern class NegOf(α: Type) → Type = Neg from Foo.Bar
extern class OfNumeral(α: Type, n: ℕ) → Type = OfNat from Init.Prelude
extern Numeral({α: Type}, n: ℕ, self: OfNumeral(α, n)) → α = OfNat.ofNat from Init.Prelude
extern ZeroNumeral({α: Type}, a: ZeroOf(α)) → OfNumeral(α, 0) = Zero.toOfNat0 from Foo.Bar
extern OneNumeral({α: Type}, a: OneOf(α)) → OfNumeral(α, 1) = One.toOfNat1 from Foo.Bar
extern Negative({α: Type}, self: NegOf(α), a: α) → α = Neg.neg from Init.Prelude
extern Algebra(R: Type, a: R, b: R) → Type = QuaternionAlgebra from Foo.Bar
extern Quaternion(R: Type, z: ZeroOf(R), o: OneOf(R), n: NegOf(R)) → Type = Quaternion from Foo.Bar unfolds to Algebra(R, Negative{n}(Numeral(1){OneNumeral{o}}), Numeral(0){ZeroNumeral{z}})
''';

  /// `q` of `Quaternion(R)`, given where an algebra at [a] and [b] is taken.
  String given(String a, String b) =>
      '${quaternions}theorem t(R: Type, r: Ring(R), q: Quaternion(R), '
      'k: (x: Algebra(R, $a, $b)) → ℕ): k(q) = 0\n';

  test('are the numeral and the negation', () {
    expectClean(compileOne(given('-(1: R)', '(0: R)')));
  });

  test('are no other numeral, nor one without its sign', () {
    for (final (a, b) in [
      ('-(0: R)', '(0: R)'),
      ('-(1: R)', '(1: R)'),
      ('(1: R)', '(0: R)'),
    ]) {
      expect(
        errorCodes(compileOne(given(a, b))),
        contains('PL3001'),
        reason: '$a, $b',
      );
    }
  });

  test('are not, at an instance that is stated', () {
    // `o` need not be the ring's `1`.
    final source =
        '${quaternions}theorem t(R: Type, r: Ring(R), z: ZeroOf(R), '
        'o: OneOf(R), n: NegOf(R), q: Quaternion(R){z, o, n}, '
        'k: (x: Algebra(R, -(1: R), (0: R))) → ℕ): k(q) = 0\n';
    expect(errorCodes(compileOne(source)), contains('PL3001'));
  });
}
