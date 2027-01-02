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
    // None refused. 29 before 0.151.0.
    'Mathlib.Algebra.Lie.Abelian': (theorems: 37, definitions: 1),
    // 2 refused. 53 before 0.151.0.
    'Mathlib.Algebra.Lie.Ideal': (theorems: 79, definitions: 4),
    'Mathlib.Algebra.Lie.Weights.Basic': (theorems: 71, definitions: 3),
    // 6 refused. 85 before 0.157.0.
    'Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point': (
      theorems: 86,
      definitions: 6,
    ),
    'Mathlib.Data.Matrix.Block': (theorems: 113, definitions: 11),
    // 1 refused. 42 before 0.151.0.
    'Mathlib.Geometry.Convex.Cone.Pointed': (theorems: 60, definitions: 0),
    // 1 refused.
    'Mathlib.Geometry.Convex.ConvexSpace.Defs': (theorems: 96, definitions: 2),
    'Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic': (
      theorems: 53,
      definitions: 1,
    ),
    // 1 refused. 68 before 0.162.0.
    'Mathlib.Geometry.Euclidean.Projection': (theorems: 69, definitions: 1),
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
    // 6 refused. 74 before 0.159.0.
    'Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic': (
      theorems: 82,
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
    // 18 refused. 84 before 0.158.0.
    'Mathlib.LinearAlgebra.LinearPMap': (theorems: 90, definitions: 4),
    'Mathlib.LinearAlgebra.Matrix.Cartan.Basic': (theorems: 79, definitions: 8),
    'Mathlib.LinearAlgebra.Matrix.Rank': (theorems: 74, definitions: 2),
    'Mathlib.LinearAlgebra.Matrix.RowCol': (theorems: 73, definitions: 4),
    // 2 refused. 139 before 0.151.0.
    'Mathlib.RepresentationTheory.Intertwining': (
      theorems: 141,
      definitions: 4,
    ),
  });
}
