// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on dual numbers, free
/// algebras and free abelian groups, supports of submonoids, primes, greatest
/// common divisors, characteristics of algebras, and actions with a zero, added
/// in 0.160.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Algebra.CharP.Algebra': (theorems: 27, definitions: 0),
    // None refused.
    'Mathlib.Algebra.DualNumber': (theorems: 25, definitions: 1),
    // None refused.
    'Mathlib.Algebra.FreeAbelianGroup.Finsupp': (theorems: 24, definitions: 4),
    // 5 refused.
    'Mathlib.Algebra.FreeAlgebra': (theorems: 33, definitions: 9),
    // None refused.
    'Mathlib.Algebra.GCDMonoid.Nat': (theorems: 22, definitions: 1),
    // None refused.
    'Mathlib.Algebra.Group.Submonoid.Support': (theorems: 52, definitions: 4),
    // None refused.
    'Mathlib.Algebra.GroupWithZero.Action.Defs': (theorems: 39, definitions: 4),
    // None refused.
    'Mathlib.Algebra.Notation.Pi.Basic': (theorems: 42, definitions: 2),
    // None refused.
    'Mathlib.Algebra.Prime.Lemmas': (theorems: 24, definitions: 0),
    // None refused.
    'Mathlib.Algebra.Ring.Subring.Pointwise': (theorems: 23, definitions: 0),
  });
}
