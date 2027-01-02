// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on integers, rationals and
/// binary numerals, extended reals, multinomials, the Möbius function,
/// multiplicative characters, roots of unity and heights, added in 0.151.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Data.EReal.Basic': (theorems: 162, definitions: 4),
    'Mathlib.Data.Int.Init': (theorems: 63, definitions: 3),
    // 5 refused.
    'Mathlib.Data.Nat.BinaryRec': (theorems: 21, definitions: 1),
    // 2 refused.
    'Mathlib.Data.Nat.Choose.Multinomial': (theorems: 38, definitions: 3),
    'Mathlib.Data.Nat.Count': (theorems: 29, definitions: 1),
    // None refused. 112 before 0.162.0, without casts into it.
    'Mathlib.Data.Num.Lemmas': (theorems: 119, definitions: 5),
    'Mathlib.Data.Rat.Lemmas': (theorems: 64, definitions: 1),
    'Mathlib.NumberTheory.ArithmeticFunction.Moebius': (
      theorems: 35,
      definitions: 0,
    ),
    // None refused. 32 before 0.157.0.
    'Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots': (
      theorems: 35,
      definitions: 0,
    ),
    'Mathlib.NumberTheory.Height.Basic': (theorems: 84, definitions: 7),
    'Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable': (
      theorems: 35,
      definitions: 2,
    ),
    // 1 refused.
    'Mathlib.NumberTheory.MulChar.Basic': (theorems: 72, definitions: 7),
  });
}
