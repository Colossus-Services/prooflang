// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on densities of kernels,
/// Gaussian distributions, moments, conditionally independent functions,
/// changes of variables, `L²` and locally integrable functions, and null
/// measurable sets, added in 0.153.0.
void main() {
  roundTripSuite(const {
    'Mathlib.MeasureTheory.Function.Jacobian': (theorems: 30, definitions: 0),
    'Mathlib.MeasureTheory.Function.L2Space': (theorems: 24, definitions: 0),
    'Mathlib.MeasureTheory.Function.LocallyIntegrable': (
      theorems: 111,
      definitions: 2,
    ),
    'Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic': (
      theorems: 165,
      definitions: 5,
    ),
    'Mathlib.MeasureTheory.Integral.SetToL1.L1': (theorems: 30, definitions: 0),
    // None refused. 71 before 0.162.0.
    'Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated': (
      theorems: 72,
      definitions: 6,
    ),
    'Mathlib.MeasureTheory.Measure.NullMeasurable': (
      theorems: 77,
      definitions: 2,
    ),
    'Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving': (
      theorems: 66,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.OuterMeasure.Induced': (
      theorems: 51,
      definitions: 2,
    ),
    // 8 refused.
    'Mathlib.Probability.Distributions.Gaussian.Real': (
      theorems: 72,
      definitions: 3,
    ),
    'Mathlib.Probability.Independence.Kernel.IndepFun': (
      theorems: 77,
      definitions: 2,
    ),
    'Mathlib.Probability.Kernel.Composition.Prod': (
      theorems: 36,
      definitions: 1,
    ),
    'Mathlib.Probability.Kernel.Disintegration.Density': (
      theorems: 55,
      definitions: 2,
    ),
    'Mathlib.Probability.Kernel.RadonNikodym': (theorems: 57, definitions: 4),
    'Mathlib.Probability.Moments.Basic': (theorems: 74, definitions: 4),
  });
}
