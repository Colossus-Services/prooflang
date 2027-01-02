// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on root systems, extensions
/// and Cartan subalgebras of Lie algebras, the symplectic group, centroids,
/// tensor products of graded algebras and positive operators, added in 0.158.0.
void main() {
  roundTripSuite(const {
    // 14 refused.
    'Mathlib.Algebra.Lie.Extension': (theorems: 33, definitions: 1),
    // 1 refused.
    'Mathlib.Algebra.Lie.Weights.Cartan': (theorems: 23, definitions: 0),
    // None refused. 1 before 0.162.0.
    'Mathlib.Analysis.CStarAlgebra.Module.Constructions': (
      theorems: 16,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.LinearAlgebra.AffineSpace.Centroid': (
      theorems: 25,
      definitions: 3,
    ),
    // None refused.
    'Mathlib.LinearAlgebra.Matrix.DotProduct': (theorems: 24, definitions: 0),
    // None refused.
    'Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas': (
      theorems: 25,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.LinearAlgebra.RootSystem.Reduced': (theorems: 28, definitions: 0),
    // None refused.
    'Mathlib.LinearAlgebra.SymplecticGroup': (theorems: 21, definitions: 2),
    // 2 refused.
    'Mathlib.LinearAlgebra.TensorProduct.Graded.Internal': (
      theorems: 28,
      definitions: 1,
    ),
    // 7 refused.
    'Mathlib.LinearAlgebra.TensorProduct.Subalgebra': (
      theorems: 18,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive': (
      theorems: 35,
      definitions: 0,
    ),
  });
}
