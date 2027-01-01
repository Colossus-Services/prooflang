// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on derivatives, manifolds,
/// vector bundles, normed spaces and the continuous functional calculus, added
/// in 0.150.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Analysis.Asymptotics.Theta': (theorems: 70, definitions: 0),
    // 14 refused. 13 before 0.152.0: the one more, `RCLikeToStarRing`, is an
    // instance only refused statements mention.
    'Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances': (
      theorems: 20,
      definitions: 0,
    ),
    // 47 refused.
    'Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital': (
      theorems: 50,
      definitions: 0,
    ),
    // None refused. 103 before 0.151.0.
    'Mathlib.Analysis.Calculus.ContDiff.Comp': (theorems: 106, definitions: 0),
    'Mathlib.Analysis.Calculus.FDeriv.Const': (theorems: 85, definitions: 0),
    // 4 refused.
    'Mathlib.Analysis.Calculus.FDeriv.Mul': (theorems: 125, definitions: 0),
    'Mathlib.Analysis.Convex.Deriv': (theorems: 106, definitions: 0),
    'Mathlib.Analysis.LocallyConvex.Separation': (theorems: 30, definitions: 0),
    // 2 refused. 156 before 0.152.0.
    'Mathlib.Analysis.Normed.Affine.Isometry': (theorems: 157, definitions: 3),
    // None refused. 66 before 0.151.0, 67 before 0.154.0.
    'Mathlib.Analysis.Normed.Algebra.Spectrum': (theorems: 69, definitions: 1),
    'Mathlib.Analysis.Normed.Group.Continuity': (theorems: 120, definitions: 0),
    'Mathlib.Analysis.Normed.Group.Ultra': (theorems: 93, definitions: 0),
    // 3 refused. 127 before 0.152.0.
    'Mathlib.Analysis.Normed.Lp.lpSpace': (theorems: 131, definitions: 1),
    'Mathlib.Analysis.Normed.Module.Alternating.Basic': (
      theorems: 78,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.Analysis.Normed.Module.Multilinear.Basic': (
      theorems: 105,
      definitions: 3,
    ),
    // None refused. 45 before 0.157.0.
    'Mathlib.Analysis.Normed.Operator.Banach': (theorems: 46, definitions: 1),
    'Mathlib.Geometry.Manifold.ContMDiff.Defs': (theorems: 101, definitions: 5),
    'Mathlib.Geometry.Manifold.ContMDiff.NormedSpace': (
      theorems: 66,
      definitions: 0,
    ),
    'Mathlib.Geometry.Manifold.MFDeriv.NormedSpace': (
      theorems: 102,
      definitions: 0,
    ),
    'Mathlib.Topology.Order.LocalExtr': (theorems: 114, definitions: 6),
    // 11 refused.
    'Mathlib.Topology.VectorBundle.Basic': (theorems: 111, definitions: 8),
  });
}
