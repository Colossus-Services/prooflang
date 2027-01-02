// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on saturated submonoids,
/// greatest common divisors of multisets, rounding, stabilizers of sets, the
/// cycles of spectral objects, quotients of rings, star-linear maps, dihedral
/// groups, orientations, Geck's construction and submodules of tensor products,
/// added in 0.156.0.
void main() {
  roundTripSuite(const {
    // 2 refused.
    'Mathlib.Algebra.GCDMonoid.Multiset': (theorems: 30, definitions: 2),
    'Mathlib.Algebra.Group.Fin.Tuple': (theorems: 34, definitions: 0),
    // 2 refused.
    'Mathlib.Algebra.Group.Submonoid.Saturation': (
      theorems: 71,
      definitions: 4,
    ),
    // 1 refused.
    'Mathlib.Algebra.GroupWithZero.Range': (theorems: 33, definitions: 1),
    // 8 refused.
    'Mathlib.Algebra.Homology.SpectralObject.Cycles': (
      theorems: 67,
      definitions: 4,
    ),
    'Mathlib.Algebra.Order.Round': (theorems: 30, definitions: 1),
    'Mathlib.Algebra.Pointwise.Stabilizer': (theorems: 64, definitions: 0),
    'Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree': (
      theorems: 34,
      definitions: 0,
    ),
    // None refused. 32 before 0.159.0.
    'Mathlib.Algebra.RingQuot': (theorems: 34, definitions: 2),
    'Mathlib.Algebra.Star.LinearMap': (theorems: 31, definitions: 0),
    // 3 refused.
    'Mathlib.GroupTheory.SpecificGroups.Dihedral': (
      theorems: 38,
      definitions: 0,
    ),
    // 2 refused.
    'Mathlib.LinearAlgebra.Orientation': (theorems: 30, definitions: 1),
    // 24 refused.
    'Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basic': (
      theorems: 13,
      definitions: 2,
    ),
    // 5 refused.
    'Mathlib.LinearAlgebra.TensorProduct.Submodule': (
      theorems: 24,
      definitions: 0,
    ),
  });
}
