// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on immersions, Lie monoids
/// and pullbacks of vector fields, trivializations of bundles, convex cones,
/// oriented angles and rotations, signed distances, centroids of simplices,
/// linearly disjoint submodules and transvections, added in 0.154.0.
void main() {
  roundTripSuite(const {
    // 1 refused.
    'Mathlib.Geometry.Convex.Cone.Basic': (theorems: 78, definitions: 7),
    'Mathlib.Geometry.Euclidean.Angle.Oriented.Basic': (
      theorems: 130,
      definitions: 0,
    ),
    'Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation': (
      theorems: 49,
      definitions: 0,
    ),
    'Mathlib.Geometry.Euclidean.SignedDist': (theorems: 49, definitions: 0),
    'Mathlib.Geometry.Manifold.Algebra.Monoid': (theorems: 100, definitions: 0),
    'Mathlib.Geometry.Manifold.ContMDiff.Basic': (theorems: 60, definitions: 0),
    'Mathlib.Geometry.Manifold.Immersion': (theorems: 86, definitions: 5),
    'Mathlib.Geometry.Manifold.Instances.Real': (theorems: 53, definitions: 0),
    // None refused. 55 before 0.158.0.
    'Mathlib.Geometry.Manifold.MFDeriv.Atlas': (theorems: 57, definitions: 0),
    'Mathlib.Geometry.Manifold.VectorField.Pullback': (
      theorems: 54,
      definitions: 2,
    ),
    'Mathlib.LinearAlgebra.AffineSpace.Ordered': (theorems: 47, definitions: 0),
    // None refused. 46 before 0.159.0.
    'Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid': (
      theorems: 50,
      definitions: 2,
    ),
    'Mathlib.LinearAlgebra.LinearDisjoint': (theorems: 51, definitions: 0),
    'Mathlib.LinearAlgebra.Matrix.Transvection': (theorems: 52, definitions: 5),
    // 2 refused.
    'Mathlib.Topology.FiberBundle.Trivialization': (
      theorems: 158,
      definitions: 10,
    ),
  });
}
