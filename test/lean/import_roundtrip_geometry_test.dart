// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on affine and Euclidean
/// geometry, elliptic curves, matrices, Lie algebras and representations,
/// added in 0.150.0.
void main() {
  roundTripSuite(const {
    // 11 refused.
    'Mathlib.Algebra.Lie.Abelian': (theorems: 29, definitions: 1),
    // 35 refused.
    'Mathlib.Algebra.Lie.Ideal': (theorems: 53, definitions: 3),
    'Mathlib.Algebra.Lie.Weights.Basic': (theorems: 71, definitions: 3),
    // 7 refused.
    'Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point': (
      theorems: 85,
      definitions: 6,
    ),
    'Mathlib.Data.Matrix.Block': (theorems: 113, definitions: 11),
    // 19 refused.
    'Mathlib.Geometry.Convex.Cone.Pointed': (theorems: 42, definitions: 0),
    // 1 refused.
    'Mathlib.Geometry.Convex.ConvexSpace.Defs': (theorems: 96, definitions: 2),
    'Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic': (
      theorems: 53,
      definitions: 1,
    ),
    // 2 refused.
    'Mathlib.Geometry.Euclidean.Projection': (theorems: 68, definitions: 1),
    'Mathlib.LinearAlgebra.AffineSpace.Combination': (
      theorems: 89,
      definitions: 2,
    ),
    'Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional': (
      theorems: 104,
      definitions: 2,
    ),
    'Mathlib.LinearAlgebra.AffineSpace.Midpoint': (
      theorems: 42,
      definitions: 1,
    ),
    // 14 refused.
    'Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic': (
      theorems: 74,
      definitions: 3,
    ),
    // 4 refused.
    'Mathlib.LinearAlgebra.Alternating.Basic': (theorems: 117, definitions: 0),
    // 1 refused.
    'Mathlib.LinearAlgebra.Contraction': (theorems: 44, definitions: 0),
    'Mathlib.LinearAlgebra.LinearIndependent.Lemmas': (
      theorems: 81,
      definitions: 1,
    ),
    // 24 refused.
    'Mathlib.LinearAlgebra.LinearPMap': (theorems: 84, definitions: 4),
    'Mathlib.LinearAlgebra.Matrix.Cartan.Basic': (theorems: 79, definitions: 8),
    'Mathlib.LinearAlgebra.Matrix.Rank': (theorems: 74, definitions: 2),
    'Mathlib.LinearAlgebra.Matrix.RowCol': (theorems: 73, definitions: 4),
    // 4 refused.
    'Mathlib.RepresentationTheory.Intertwining': (
      theorems: 139,
      definitions: 4,
    ),
  });
}
