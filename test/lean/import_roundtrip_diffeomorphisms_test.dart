// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on diffeomorphisms,
/// manifolds and fiber bundles, spheres and circumcenters, and affine bases and
/// equivalences, added in 0.152.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.Torsor.Basic': (theorems: 61, definitions: 1),
    'Mathlib.Geometry.Euclidean.Angle.Sphere': (theorems: 42, definitions: 0),
    'Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle': (
      theorems: 54,
      definitions: 0,
    ),
    // 6 refused.
    'Mathlib.Geometry.Euclidean.Circumcenter': (theorems: 56, definitions: 3),
    // 3 refused.
    'Mathlib.Geometry.Euclidean.Sphere.Basic': (theorems: 83, definitions: 1),
    'Mathlib.Geometry.Euclidean.Sphere.Tangent': (theorems: 63, definitions: 8),
    'Mathlib.Geometry.Manifold.Diffeomorph': (theorems: 87, definitions: 1),
    // 12 refused. 82 before 0.157.0.
    'Mathlib.Geometry.Manifold.IsManifold.Basic': (
      theorems: 84,
      definitions: 7,
    ),
    'Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary': (
      theorems: 57,
      definitions: 4,
    ),
    // 11 refused.
    'Mathlib.Geometry.Manifold.LocalInvariantProperties': (
      theorems: 69,
      definitions: 3,
    ),
    // None refused. 68 before 0.157.0.
    'Mathlib.Geometry.Manifold.VectorBundle.Basic': (
      theorems: 69,
      definitions: 1,
    ),
    // None refused. 130 before 0.157.0.
    'Mathlib.LinearAlgebra.AffineSpace.AffineEquiv': (
      theorems: 131,
      definitions: 4,
    ),
    'Mathlib.LinearAlgebra.AffineSpace.Basis': (theorems: 42, definitions: 2),
    'Mathlib.LinearAlgebra.AffineSpace.Independent': (
      theorems: 109,
      definitions: 2,
    ),
    // 3 refused.
    'Mathlib.Topology.FiberBundle.Basic': (theorems: 76, definitions: 2),
    // 2 refused.
    'Mathlib.Topology.PartitionOfUnity': (theorems: 69, definitions: 5),
  });
}
