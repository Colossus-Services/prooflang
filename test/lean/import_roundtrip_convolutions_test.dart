// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on convolutions,
/// compositions of power series, meromorphic functions, inner products,
/// locally convex spaces and inverse trigonometric functions, added in 0.152.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Analysis.Analytic.CPolynomialDef': (theorems: 60, definitions: 1),
    'Mathlib.Analysis.Analytic.Composition': (theorems: 66, definitions: 2),
    'Mathlib.Analysis.Analytic.ConvergenceRadius': (
      theorems: 56,
      definitions: 2,
    ),
    'Mathlib.Analysis.Calculus.FDeriv.Congr': (theorems: 54, definitions: 0),
    'Mathlib.Analysis.Complex.UpperHalfPlane.Basic': (
      theorems: 47,
      definitions: 2,
    ),
    'Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic': (
      theorems: 45,
      definitions: 1,
    ),
    'Mathlib.Analysis.Convex.Jensen': (theorems: 38, definitions: 0),
    'Mathlib.Analysis.Convolution': (theorems: 72, definitions: 0),
    // 3 refused.
    'Mathlib.Analysis.Distribution.TemperedDistribution': (
      theorems: 36,
      definitions: 0,
    ),
    // 4 refused.
    'Mathlib.Analysis.InnerProductSpace.Defs': (theorems: 55, definitions: 1),
    // 1 refused.
    'Mathlib.Analysis.InnerProductSpace.LinearMap': (
      theorems: 46,
      definitions: 1,
    ),
    'Mathlib.Analysis.LocallyConvex.AbsConvex': (theorems: 49, definitions: 3),
    'Mathlib.Analysis.LocallyConvex.BalancedCoreHull': (
      theorems: 37,
      definitions: 3,
    ),
    'Mathlib.Analysis.Meromorphic.NormalForm': (theorems: 77, definitions: 3),
    'Mathlib.Analysis.Normed.Group.Pointwise': (theorems: 124, definitions: 0),
    'Mathlib.Analysis.Normed.Operator.NNNorm': (theorems: 44, definitions: 0),
    'Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic':
        (theorems: 36, definitions: 0),
    'Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds': (
      theorems: 42,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex': (
      theorems: 56,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse': (
      theorems: 107,
      definitions: 1,
    ),
  });
}
