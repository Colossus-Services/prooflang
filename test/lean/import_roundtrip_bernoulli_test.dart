// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on Bernoulli's and the
/// binomial distribution, the covariance as a bilinear form, the completeness of
/// Lᵖ, measures exhausted by sets and p-adic measures, added in 0.162.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.MeasureTheory.Function.LpSpace.Complete': (
      theorems: 17,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.MeasureTheory.Measure.Decomposition.Exhaustion': (
      theorems: 21,
      definitions: 4,
    ),
    // None refused.
    'Mathlib.NumberTheory.Padics.Measure.Basic': (theorems: 24, definitions: 1),
    // None refused.
    'Mathlib.Probability.Distributions.Bernoulli': (
      theorems: 21,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.Probability.Distributions.Binomial': (
      theorems: 21,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.Probability.Moments.CovarianceBilin': (
      theorems: 21,
      definitions: 0,
    ),
  });
}
