// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on Gaussian laws and
/// Fernique's theorem, posterior kernels, complex moments, uniform measures, the
/// volume of balls and measures trimmed to a σ-algebra, added in 0.159.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity': (
      theorems: 25,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.MeasureTheory.Measure.Haar.NormedSpace': (
      theorems: 25,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls': (
      theorems: 23,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.MeasureTheory.Measure.Trim': (theorems: 24, definitions: 0),
    // None refused.
    'Mathlib.Probability.Distributions.Fernique': (
      theorems: 24,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence': (
      theorems: 17,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.Probability.Kernel.Posterior': (theorems: 23, definitions: 0),
    // None refused.
    'Mathlib.Probability.Moments.ComplexMGF': (theorems: 23, definitions: 1),
    // None refused.
    'Mathlib.Probability.UniformOn': (theorems: 24, definitions: 1),
  });
}
