// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on finite intervals,
/// limits of successors, setoids, homomorphisms of ordered structures and of
/// actions, absolute values, geometric sums, the construction of the reals and
/// vectors, added in 0.147.0.
void main() {
  roundTripSuite(const {
    // None refused, but for the modules that say otherwise.
    'Mathlib.Order.Interval.Finset.Defs': (theorems: 136, definitions: 10),
    'Mathlib.Order.ConditionallyCompleteLattice.Indexed': (
      theorems: 118,
      definitions: 0,
    ),
    'Mathlib.Order.SuccPred.Limit': (theorems: 196, definitions: 2),
    // 6 refused.
    'Mathlib.Order.Setoid.Basic': (theorems: 74, definitions: 3),
    'Mathlib.Order.Hom.CompleteLattice': (theorems: 133, definitions: 0),
    'Mathlib.Order.Fin.Basic': (theorems: 87, definitions: 9),
    'Mathlib.Order.Filter.Cofinite': (theorems: 54, definitions: 1),
    'Mathlib.Algebra.Ring.GeomSum': (theorems: 54, definitions: 0),
    'Mathlib.Algebra.Order.Ring.Abs': (theorems: 56, definitions: 0),
    'Mathlib.Algebra.Order.Group.Unbundled.Abs': (
      theorems: 108,
      definitions: 4,
    ),
    'Mathlib.Algebra.Order.Hom.Monoid': (theorems: 182, definitions: 6),
    'Mathlib.Algebra.GroupWithZero.NonZeroDivisors': (
      theorems: 72,
      definitions: 0,
    ),
    // 1 refused. 50 before 0.153.0.
    'Mathlib.Algebra.Order.Archimedean.Real.Basic': (
      theorems: 51,
      definitions: 0,
    ),
    'Mathlib.Algebra.Star.Unitary': (theorems: 76, definitions: 0),
    // 7 refused, on the Cauchy sequences a real number is a class of.
    'Mathlib.Basic.Real.Basic': (theorems: 48, definitions: 3),
    // 1 refused.
    'Mathlib.Data.PNat.Basic': (theorems: 57, definitions: 2),
    // 2 refused. 81 before 0.148.0, 82 before 0.152.0.
    'Mathlib.Data.Vector.Basic': (theorems: 84, definitions: 1),
    // 5 refused.
    'Mathlib.GroupTheory.GroupAction.Hom': (theorems: 166, definitions: 4),
  });
}
