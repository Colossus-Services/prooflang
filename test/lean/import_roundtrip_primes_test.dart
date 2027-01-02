// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on prime elements and their
/// powers in a number, the Frobenius map, trinomials, continued fractions,
/// residue fields, ramification and standard smooth maps, added in 0.158.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Algebra.CharP.Frobenius': (theorems: 25, definitions: 0),
    // None refused.
    'Mathlib.Algebra.ContinuedFractions.Computation.Translations': (
      theorems: 24,
      definitions: 0,
    ),
    // 6 refused.
    'Mathlib.Algebra.DirectSum.Ring': (theorems: 38, definitions: 2),
    // None refused.
    'Mathlib.Algebra.Polynomial.CoeffList': (theorems: 25, definitions: 1),
    // None refused.
    'Mathlib.Algebra.Polynomial.UnitTrinomial': (theorems: 25, definitions: 2),
    // None refused.
    'Mathlib.Algebra.Prime.Defs': (theorems: 25, definitions: 1),
    // None refused.
    'Mathlib.Algebra.Ring.NonZeroDivisors': (theorems: 26, definitions: 0),
    // None refused.
    'Mathlib.Data.Nat.Choose.Factorization': (theorems: 24, definitions: 0),
    // None refused.
    'Mathlib.Data.Nat.PadicValNat': (theorems: 38, definitions: 1),
    // 1 refused.
    'Mathlib.Data.ZMod.ValMinAbs': (theorems: 24, definitions: 0),
    // None refused.
    'Mathlib.RingTheory.Ideal.Prod': (theorems: 24, definitions: 0),
    // 3 refused.
    'Mathlib.RingTheory.LocalProperties.Exactness': (
      theorems: 21,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.RingTheory.LocalRing.ResidueField.Basic': (
      theorems: 27,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.RingTheory.RamificationInertia.Ramification': (
      theorems: 39,
      definitions: 1,
    ),
    // 5 refused.
    'Mathlib.RingTheory.RingHom.StandardSmooth': (theorems: 19, definitions: 2),
  });
}
