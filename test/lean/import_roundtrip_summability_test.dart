// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on `ℓ²` sums, the
/// Gram–Schmidt process, symmetric and compact operators, the Laplacian,
/// quasiconvex functions, differential equations, divisors of meromorphic
/// functions, the cotangent and hypergeometric series, added in 0.155.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Analysis.Asymptotics.Ring': (theorems: 43, definitions: 0),
    'Mathlib.Analysis.Asymptotics.SuperpolynomialDecay': (
      theorems: 34,
      definitions: 1,
    ),
    'Mathlib.Analysis.BoxIntegral.Partition.Split': (
      theorems: 39,
      definitions: 4,
    ),
    'Mathlib.Analysis.BoxIntegral.UnitPartition': (
      theorems: 34,
      definitions: 2,
    ),
    // 6 refused.
    'Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno': (
      theorems: 49,
      definitions: 3,
    ),
    'Mathlib.Analysis.Calculus.FormalMultilinearSeries': (
      theorems: 44,
      definitions: 6,
    ),
    'Mathlib.Analysis.Complex.ReImTopology': (theorems: 58, definitions: 0),
    'Mathlib.Analysis.Convex.Continuous': (theorems: 34, definitions: 0),
    'Mathlib.Analysis.Convex.Quasiconvex': (theorems: 41, definitions: 3),
    'Mathlib.Analysis.Convex.StdSimplex': (theorems: 49, definitions: 0),
    'Mathlib.Analysis.Distribution.TemperateGrowth': (
      theorems: 49,
      definitions: 2,
    ),
    'Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho': (
      theorems: 35,
      definitions: 1,
    ),
    'Mathlib.Analysis.InnerProductSpace.Laplacian': (
      theorems: 36,
      definitions: 3,
    ),
    // 2 refused.
    'Mathlib.Analysis.InnerProductSpace.Symmetric': (
      theorems: 45,
      definitions: 1,
    ),
    // 5 refused.
    'Mathlib.Analysis.InnerProductSpace.l2Space': (
      theorems: 46,
      definitions: 0,
    ),
    'Mathlib.Analysis.Meromorphic.Divisor': (theorems: 47, definitions: 0),
    'Mathlib.Analysis.Meromorphic.TrailingCoefficient': (
      theorems: 37,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.Analysis.Normed.Group.Quotient': (theorems: 45, definitions: 0),
    // 1 refused.
    'Mathlib.Analysis.Normed.Group.SemiNormedGrp': (
      theorems: 68,
      definitions: 9,
    ),
    // 3 refused.
    'Mathlib.Analysis.Normed.Module.WeakDual': (theorems: 32, definitions: 0),
    'Mathlib.Analysis.Normed.Operator.Compact.Basic': (
      theorems: 42,
      definitions: 1,
    ),
    'Mathlib.Analysis.ODE.PicardLindelof': (theorems: 53, definitions: 1),
    'Mathlib.Analysis.SpecialFunctions.Complex.CircleMap': (
      theorems: 35,
      definitions: 1,
    ),
    // None refused. 38 before 0.162.0.
    'Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs': (
      theorems: 43,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric': (
      theorems: 36,
      definitions: 2,
    ),
    'Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv': (
      theorems: 36,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent': (
      theorems: 29,
      definitions: 0,
    ),
  });
}
