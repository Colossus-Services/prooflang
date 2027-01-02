// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on slopes, Lagrange
/// interpolation, incenters, oriented right angles, dual cones, perfect
/// pairings, homomorphisms of root systems and Cartan matrices, added in
/// 0.153.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Geometry.Convex.Cone.Dual': (theorems: 26, definitions: 0),
    'Mathlib.Geometry.Euclidean.Angle.Oriented.RightAngle': (
      theorems: 81,
      definitions: 0,
    ),
    // None refused. 142 before 0.159.0, 151 before 0.162.0.
    'Mathlib.Geometry.Euclidean.Incenter.Basic': (
      theorems: 160,
      definitions: 9,
    ),
    // 1 refused.
    'Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs': (
      theorems: 165,
      definitions: 3,
    ),
    'Mathlib.LinearAlgebra.AffineSpace.Slope': (theorems: 27, definitions: 1),
    'Mathlib.LinearAlgebra.Lagrange': (theorems: 77, definitions: 4),
    'Mathlib.LinearAlgebra.Matrix.BilinearForm': (theorems: 78, definitions: 3),
    // 1 refused.
    'Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff': (
      theorems: 30,
      definitions: 1,
    ),
    'Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo': (
      theorems: 34,
      definitions: 5,
    ),
    'Mathlib.LinearAlgebra.Matrix.Nondegenerate': (
      theorems: 30,
      definitions: 2,
    ),
    'Mathlib.LinearAlgebra.PerfectPairing.Basic': (
      theorems: 38,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.LinearAlgebra.RootSystem.CartanMatrix': (
      theorems: 27,
      definitions: 1,
    ),
    // 1 refused.
    'Mathlib.LinearAlgebra.RootSystem.Defs': (theorems: 110, definitions: 3),
    'Mathlib.LinearAlgebra.RootSystem.Hom': (theorems: 89, definitions: 0),
  });
}
