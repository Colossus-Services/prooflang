// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the finite sums and products, the
/// natural numbers' functions and the algebra under them, added in 0.132.0.
void main() {
  roundTripSuite(const {
    // None of this module parsed before 0.132.0: `s.prod f`, at an `f` that
    // is no λ, had no spelling. 283 before 0.134.0, without `prod_congr_set`
    // and its sum (`Finset.univ` on a set's elements). 4 refused:
    // `Finset.fold` (2) and a truncated subtraction beside another instance
    // (2).
    'Mathlib.Algebra.BigOperators.Group.Finset.Basic': (
      theorems: 285,
      definitions: 0,
    ),
    // 3 refused: `|∑ …|` beside another instance.
    'Mathlib.Algebra.Order.BigOperators.Group.Finset': (
      theorems: 178,
      definitions: 0,
    ),
    // 16 refused: casts of ℕ and ℤ into any ring.
    'Mathlib.Algebra.BigOperators.Ring.Finset': (theorems: 36, definitions: 0),
    // 2 refused: `+` beside another instance.
    'Mathlib.Algebra.BigOperators.Intervals': (theorems: 55, definitions: 0),
    // 8 refused: casts, into any ring (5) or of a term of unknown type (3).
    'Mathlib.Data.Nat.Choose.Sum': (theorems: 16, definitions: 0),
    // 1 refused: a cast of a term of unknown type.
    'Mathlib.Data.Nat.Totient': (theorems: 44, definitions: 0),
    'Mathlib.Data.Nat.GCD.Basic': (theorems: 57, definitions: 0),
    'Mathlib.Data.Nat.Prime.Basic': (theorems: 55, definitions: 0),
    'Mathlib.Data.Nat.Choose.Basic': (theorems: 57, definitions: 1),
    'Mathlib.Data.Nat.Sqrt': (theorems: 34, definitions: 0),
    'Mathlib.Algebra.Divisibility.Basic': (theorems: 55, definitions: 3),
    'Mathlib.Algebra.Ring.Basic': (theorems: 46, definitions: 2),
    // 5 refused: `*`, `^` and `0` beside another instance.
    'Mathlib.Algebra.GroupWithZero.Basic': (theorems: 80, definitions: 0),
    // 2 refused: `1` and `0` beside another instance.
    'Mathlib.Algebra.Group.Units.Basic': (theorems: 146, definitions: 0),
    'Mathlib.Algebra.Group.Even': (theorems: 42, definitions: 2),
    'Mathlib.Algebra.Group.Commute.Basic': (theorems: 50, definitions: 0),
  });
}
