// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on linear and exponential
/// growth, continuously polynomial and meromorphic functions, continuous
/// differentiability, implicit functions, segments, star and strictly convex
/// sets, the unit disc, Mahler measures, angles and the sigmoid, added in
/// 0.154.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Analysis.Analytic.CPolynomial': (theorems: 80, definitions: 0),
    'Mathlib.Analysis.Asymptotics.Arith': (theorems: 105, definitions: 0),
    'Mathlib.Analysis.Asymptotics.ExpGrowth': (theorems: 65, definitions: 3),
    // 1 refused.
    'Mathlib.Analysis.Asymptotics.LinearGrowth': (theorems: 63, definitions: 4),
    'Mathlib.Analysis.BoxIntegral.Partition.Tagged': (
      theorems: 60,
      definitions: 8,
    ),
    'Mathlib.Analysis.Calculus.ContDiff.Basic': (theorems: 83, definitions: 0),
    // 2 refused.
    'Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries': (
      theorems: 109,
      definitions: 2,
    ),
    'Mathlib.Analysis.Calculus.Deriv.Abs': (theorems: 45, definitions: 0),
    'Mathlib.Analysis.Calculus.FDeriv.Measurable': (
      theorems: 49,
      definitions: 6,
    ),
    // 1 refused.
    'Mathlib.Analysis.Calculus.Implicit': (theorems: 53, definitions: 2),
    'Mathlib.Analysis.Complex.UnitDisc.Basic': (theorems: 83, definitions: 5),
    'Mathlib.Analysis.Convex.EGauge': (theorems: 49, definitions: 1),
    'Mathlib.Analysis.Convex.Segment': (theorems: 79, definitions: 2),
    'Mathlib.Analysis.Convex.Star': (theorems: 50, definitions: 1),
    'Mathlib.Analysis.Convex.Strict': (theorems: 50, definitions: 1),
    'Mathlib.Analysis.Meromorphic.Basic': (theorems: 160, definitions: 3),
    'Mathlib.Analysis.Polynomial.MahlerMeasure': (theorems: 50, definitions: 3),
    'Mathlib.Analysis.SpecialFunctions.Arsinh': (theorems: 55, definitions: 4),
    'Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation':
        (theorems: 47, definitions: 3),
    'Mathlib.Analysis.SpecialFunctions.Sigmoid': (theorems: 56, definitions: 2),
    'Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle': (
      theorems: 175,
      definitions: 5,
    ),
  });
}
