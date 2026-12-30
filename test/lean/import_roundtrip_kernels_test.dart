// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on regular measures, the
/// Lebesgue measure and decomposition, π-systems, contour integrals,
/// integration by parts, characteristic functions, probability kernels and
/// Gaussian laws, added in 0.149.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Dynamics.Ergodic.MeasurePreserving': (
      theorems: 37,
      definitions: 0,
    ),
    // 2 refused.
    'Mathlib.MeasureTheory.Constructions.Cylinders': (
      theorems: 48,
      definitions: 3,
    ),
    // None refused. 83 before 0.151.0.
    'Mathlib.MeasureTheory.Integral.CircleIntegral': (
      theorems: 86,
      definitions: 2,
    ),
    'Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts': (
      theorems: 33,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Integral.Lebesgue.Add': (
      theorems: 35,
      definitions: 0,
    ),
    // None refused. 52 before 0.153.0.
    'Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic': (
      theorems: 53,
      definitions: 2,
    ),
    'Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue': (
      theorems: 87,
      definitions: 4,
    ),
    // None refused. 73 before 0.152.0.
    'Mathlib.MeasureTheory.Measure.Lebesgue.Basic': (
      theorems: 75,
      definitions: 1,
    ),
    'Mathlib.MeasureTheory.Measure.Regular': (theorems: 101, definitions: 1),
    // 2 refused.
    'Mathlib.MeasureTheory.PiSystem': (theorems: 74, definitions: 4),
    'Mathlib.MeasureTheory.VectorMeasure.Variation.Basic': (
      theorems: 36,
      definitions: 0,
    ),
    'Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic': (
      theorems: 36,
      definitions: 0,
    ),
    'Mathlib.Probability.Kernel.Composition.MeasureComp': (
      theorems: 29,
      definitions: 0,
    ),
    'Mathlib.Probability.Kernel.Composition.MeasureCompProd': (
      theorems: 44,
      definitions: 1,
    ),
  });
}
