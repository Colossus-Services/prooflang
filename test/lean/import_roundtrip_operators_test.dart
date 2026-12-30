// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on bounded and positive
/// operators, normed groups and matrices, the exponential, multilinear maps,
/// projections, traces and Kronecker products, added in 0.149.0.
void main() {
  roundTripSuite(const {
    // 7 refused.
    'Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric': (
      theorems: 92,
      definitions: 0,
    ),
    // 2 refused.
    'Mathlib.Analysis.InnerProductSpace.Positive': (
      theorems: 80,
      definitions: 2,
    ),
    'Mathlib.Analysis.Matrix.Normed': (theorems: 93, definitions: 0),
    'Mathlib.Analysis.Normed.Affine.AddTorsor': (theorems: 49, definitions: 0),
    // None refused. 75 before 0.151.0.
    'Mathlib.Analysis.Normed.Algebra.Exponential': (
      theorems: 88,
      definitions: 0,
    ),
    'Mathlib.Analysis.Normed.Field.Lemmas': (theorems: 41, definitions: 0),
    'Mathlib.Analysis.Normed.Group.Constructions': (
      theorems: 124,
      definitions: 7,
    ),
    // 2 refused.
    'Mathlib.Analysis.Normed.Group.Hom': (theorems: 114, definitions: 8),
    'Mathlib.Analysis.Normed.Module.Ball.Pointwise': (
      theorems: 49,
      definitions: 0,
    ),
    'Mathlib.Analysis.Normed.Module.Connected': (theorems: 26, definitions: 0),
    'Mathlib.Analysis.Normed.Operator.BoundedLinearMaps': (
      theorems: 69,
      definitions: 1,
    ),
    'Mathlib.Analysis.Normed.Operator.Mul': (theorems: 35, definitions: 2),
    // 2 refused.
    'Mathlib.LinearAlgebra.Complex.Module': (theorems: 79, definitions: 3),
    'Mathlib.LinearAlgebra.Dimension.Free': (theorems: 44, definitions: 4),
    'Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition': (
      theorems: 27,
      definitions: 0,
    ),
    'Mathlib.LinearAlgebra.Finsupp.Pi': (theorems: 29, definitions: 1),
    'Mathlib.LinearAlgebra.Matrix.Basis': (theorems: 28, definitions: 0),
    'Mathlib.LinearAlgebra.Matrix.Kronecker': (theorems: 73, definitions: 3),
    'Mathlib.LinearAlgebra.Matrix.Symmetric': (theorems: 32, definitions: 1),
    // 3 refused. 115 before 0.152.0.
    'Mathlib.LinearAlgebra.Multilinear.Basic': (theorems: 116, definitions: 4),
    // 3 refused.
    'Mathlib.LinearAlgebra.Projection': (theorems: 144, definitions: 0),
    'Mathlib.LinearAlgebra.Trace': (theorems: 41, definitions: 0),
  });
}
