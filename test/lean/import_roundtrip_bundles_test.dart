// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on charted spaces, tangent
/// bundles and local frames, bump functions, spheres, Monge points, Bernoulli
/// numbers, values of the zeta function, theta functions, Gaussian integers and
/// convex bodies of number fields, added in 0.155.0.
void main() {
  roundTripSuite(const {
    // None refused. 40 before 0.159.0, 41 before 0.162.0.
    'Mathlib.Geometry.Euclidean.MongePoint': (theorems: 42, definitions: 4),
    'Mathlib.Geometry.Manifold.BumpFunction': (theorems: 44, definitions: 1),
    // None refused. 46 before 0.157.0.
    'Mathlib.Geometry.Manifold.ChartedSpace': (theorems: 49, definitions: 4),
    'Mathlib.Geometry.Manifold.Instances.Sphere': (
      theorems: 34,
      definitions: 1,
    ),
    'Mathlib.Geometry.Manifold.LocalDiffeomorph': (
      theorems: 56,
      definitions: 7,
    ),
    'Mathlib.Geometry.Manifold.VectorBundle.LocalFrame': (
      theorems: 57,
      definitions: 2,
    ),
    // 3 refused. 44 before 0.157.0.
    'Mathlib.Geometry.Manifold.VectorBundle.Tangent': (
      theorems: 45,
      definitions: 1,
    ),
    'Mathlib.NumberTheory.Bernoulli': (theorems: 29, definitions: 3),
    'Mathlib.NumberTheory.LSeries.HurwitzZetaOdd': (
      theorems: 51,
      definitions: 5,
    ),
    'Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable': (
      theorems: 34,
      definitions: 4,
    ),
    'Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody': (
      theorems: 41,
      definitions: 0,
    ),
    // None refused. 19 before 0.157.0, 34 before 0.162.0.
    'Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal': (
      theorems: 39,
      definitions: 0,
    ),
    'Mathlib.NumberTheory.ZetaValues': (theorems: 34, definitions: 0),
    // 1 refused.
    'Mathlib.NumberTheory.Zsqrtd.GaussianInt': (theorems: 34, definitions: 0),
  });
}
