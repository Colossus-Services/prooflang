// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on manifolds, the upper
/// half plane, altitudes, inversions and oriented angles, added in 0.151.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Analysis.Complex.UpperHalfPlane.Manifold': (
      theorems: 30,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction': (
      theorems: 61,
      definitions: 5,
    ),
    'Mathlib.Geometry.Convex.ConvexSpace.Module': (
      theorems: 32,
      definitions: 1,
    ),
    // 1 refused. 26 before 0.159.0, 30 before 0.162.0.
    'Mathlib.Geometry.Euclidean.Altitude': (theorems: 33, definitions: 2),
    'Mathlib.Geometry.Euclidean.Angle.Oriented.Affine': (
      theorems: 120,
      definitions: 1,
    ),
    'Mathlib.Geometry.Euclidean.Inversion.Basic': (
      theorems: 29,
      definitions: 1,
    ),
    // None refused. 28 before 0.159.0.
    'Mathlib.Geometry.Manifold.ContMDiff.Atlas': (theorems: 30, definitions: 0),
    // None refused. 161 before 0.157.0, 166 before 0.158.0.
    'Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions': (
      theorems: 196,
      definitions: 0,
    ),
    'Mathlib.Geometry.Manifold.PartitionOfUnity': (
      theorems: 81,
      definitions: 5,
    ),
    // None refused. 42 before 0.152.0, without a sum of sections at a point.
    'Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection': (
      theorems: 54,
      definitions: 1,
    ),
  });
}
