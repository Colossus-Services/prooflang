// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on Hilbert C⋆-modules, the
/// spectrum in a C⋆-algebra, equivalent absolute values, the Rayleigh quotient,
/// Gelfand's formula, unitizations, similar metric spaces, separated maps,
/// spheres and convex spaces, added in 0.157.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Analysis.AbsoluteValue.Equivalence': (
      theorems: 27,
      definitions: 1,
    ),
    // None refused. 24 before 0.162.0.
    'Mathlib.Analysis.Analytic.Binomial': (theorems: 26, definitions: 1),
    'Mathlib.Analysis.BoxIntegral.Partition.Filter': (
      theorems: 40,
      definitions: 9,
    ),
    // None refused. 22 before 0.162.0.
    'Mathlib.Analysis.CStarAlgebra.Module.Defs': (theorems: 34, definitions: 1),
    'Mathlib.Analysis.CStarAlgebra.Spectrum': (theorems: 30, definitions: 0),
    'Mathlib.Analysis.InnerProductSpace.Rayleigh': (
      theorems: 26,
      definitions: 0,
    ),
    'Mathlib.Analysis.Normed.Algebra.GelfandRadius': (
      theorems: 26,
      definitions: 1,
    ),
    'Mathlib.Analysis.Normed.Algebra.Unitization': (
      theorems: 30,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm': (
      theorems: 31,
      definitions: 1,
    ),
    // 1 refused.
    'Mathlib.Analysis.Normed.Operator.Extend': (theorems: 27, definitions: 0),
    'Mathlib.Analysis.RCLike.Inner': (theorems: 29, definitions: 1),
    'Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp': (
      theorems: 27,
      definitions: 3,
    ),
    'Mathlib.Geometry.Convex.ConvexSpace.Prod': (theorems: 27, definitions: 0),
    'Mathlib.Geometry.Euclidean.Sphere.OrthRadius': (
      theorems: 28,
      definitions: 1,
    ),
    'Mathlib.Geometry.Manifold.ContMDiffMFDeriv': (
      theorems: 30,
      definitions: 0,
    ),
    'Mathlib.Topology.Algebra.Group.ContinuousInv': (
      theorems: 92,
      definitions: 0,
    ),
    'Mathlib.Topology.Algebra.Module.Multilinear.Topology': (
      theorems: 29,
      definitions: 1,
    ),
    'Mathlib.Topology.MetricSpace.MetricSeparated': (
      theorems: 32,
      definitions: 2,
    ),
    // None refused. 30 before 0.162.0.
    'Mathlib.Topology.MetricSpace.Pseudo.Basic': (theorems: 31, definitions: 0),
    'Mathlib.Topology.MetricSpace.Similarity': (theorems: 45, definitions: 1),
    // None refused. 18 before 0.158.0.
    'Mathlib.Topology.SeparatedMap': (theorems: 27, definitions: 2),
  });
}
