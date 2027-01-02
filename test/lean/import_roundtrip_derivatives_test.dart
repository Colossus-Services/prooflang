// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on derivatives, analytic
/// functions, isometries, adjoints, `Lp` spaces, and integrals over sets and
/// intervals, added in 0.146.0.
void main() {
  roundTripSuite(const {
    // None refused, but for the modules that say otherwise.
    // 3 refused.
    'Mathlib.Analysis.Normed.Operator.LinearIsometry': (
      theorems: 221,
      definitions: 4,
    ),
    'Mathlib.Analysis.Normed.Lp.PiLp': (theorems: 134, definitions: 6),
    // 6 refused. 127 before 0.148.0, 130 before 0.162.0.
    'Mathlib.Analysis.InnerProductSpace.Adjoint': (
      theorems: 132,
      definitions: 0,
    ),
    'Mathlib.Analysis.Convex.Between': (theorems: 164, definitions: 3),
    // None refused. 195 before 0.151.0, without power series into a product.
    'Mathlib.Analysis.Analytic.Constructions': (theorems: 210, definitions: 0),
    'Mathlib.Analysis.Calculus.FDeriv.Add': (theorems: 222, definitions: 0),
    // A `StrongDual` is seen as the linear map it abbreviates.
    'Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv': (
      theorems: 148,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.Pow.Deriv': (
      theorems: 112,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Function.LpSeminorm.Basic': (
      theorems: 205,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable': (
      theorems: 163,
      definitions: 4,
    ),
    'Mathlib.MeasureTheory.Integral.IntegrableOn': (
      theorems: 155,
      definitions: 3,
    ),
    'Mathlib.MeasureTheory.Integral.Bochner.Set': (
      theorems: 136,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Integral.IntegralEqImproper': (
      theorems: 137,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus': (
      theorems: 75,
      definitions: 0,
    ),
  });
}
