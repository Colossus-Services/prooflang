// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on greatest common
/// divisors, centers, torsion, unique products, groups with zero, squarefree
/// elements and localizations of monoids, added in 0.149.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.GCDMonoid.Basic': (theorems: 168, definitions: 1),
    'Mathlib.Algebra.GCDMonoid.Finset': (theorems: 44, definitions: 2),
    'Mathlib.Algebra.Group.Center': (theorems: 87, definitions: 8),
    'Mathlib.Algebra.Group.Hom.Basic': (theorems: 60, definitions: 0),
    // 2 refused. 16 definitions before 0.162.0, without what its classes get from
    // a law of another, at their own `+` or `*`.
    'Mathlib.Algebra.Group.Monoid': (theorems: 122, definitions: 24),
    'Mathlib.Algebra.Group.Pointwise.Finset.Scalar': (
      theorems: 154,
      definitions: 0,
    ),
    'Mathlib.Algebra.Group.Subsemigroup.Basic': (theorems: 50, definitions: 2),
    'Mathlib.Algebra.Group.Torsion': (theorems: 55, definitions: 0),
    'Mathlib.Algebra.Group.UniqueProds.Basic': (theorems: 68, definitions: 2),
    'Mathlib.Algebra.Group.Units.Hom': (theorems: 63, definitions: 2),
    'Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set': (
      theorems: 26,
      definitions: 0,
    ),
    'Mathlib.Algebra.GroupWithZero.Defs': (theorems: 76, definitions: 4),
    // 1 refused.
    'Mathlib.Algebra.GroupWithZero.WithZero': (theorems: 70, definitions: 8),
    'Mathlib.Algebra.Squarefree.Basic': (theorems: 39, definitions: 1),
    // None refused. 182 before 0.162.0.
    'Mathlib.GroupTheory.MonoidLocalization.Basic': (
      theorems: 192,
      definitions: 8,
    ),
  });
}
