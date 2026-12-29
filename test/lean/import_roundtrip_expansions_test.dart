// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on power series
/// expansions, Fréchet derivatives and special functions, added in 0.151.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Analysis.Analytic.Basic': (theorems: 129, definitions: 2),
    'Mathlib.Analysis.Analytic.Linear': (theorems: 42, definitions: 0),
    'Mathlib.Analysis.Analytic.OfScalars': (theorems: 31, definitions: 0),
    'Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension': (
      theorems: 25,
      definitions: 2,
    ),
    'Mathlib.Analysis.Calculus.FDeriv.Comp': (theorems: 38, definitions: 0),
    'Mathlib.Analysis.Calculus.FDeriv.CompCLM': (theorems: 40, definitions: 0),
    'Mathlib.Analysis.Calculus.FDeriv.Linear': (theorems: 40, definitions: 0),
    'Mathlib.Analysis.Calculus.FDeriv.Symmetric': (
      theorems: 32,
      definitions: 1,
    ),
    'Mathlib.Analysis.Calculus.LocalExtr.Basic': (theorems: 27, definitions: 0),
    // 2 refused.
    'Mathlib.Analysis.Distribution.SchwartzSpace.Fourier': (
      theorems: 24,
      definitions: 0,
    ),
    'Mathlib.Analysis.MeanInequalitiesPow': (theorems: 31, definitions: 1),
    'Mathlib.Analysis.SpecialFunctions.Complex.Analytic': (
      theorems: 29,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.Complex.LogBounds': (
      theorems: 35,
      definitions: 1,
    ),
    'Mathlib.Analysis.SpecialFunctions.Gamma.Beta': (
      theorems: 29,
      definitions: 3,
    ),
    'Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral': (
      theorems: 26,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.Pow.Complex': (
      theorems: 51,
      definitions: 1,
    ),
    'Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp': (
      theorems: 161,
      definitions: 0,
    ),
    'Mathlib.Analysis.SumIntegralComparisons': (theorems: 28, definitions: 0),
  });
}
