// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on conditional
/// independence, expectations and distributions, covariance, adapted
/// processes, hitting times and upcrossings, finite measures, essential
/// suprema, the Bochner integral, curve integrals and integrals against vector
/// measures, added in 0.154.0.
void main() {
  roundTripSuite(const {
    // 2 refused.
    'Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1': (
      theorems: 47,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Function.EssSup': (theorems: 59, definitions: 2),
    'Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral': (
      theorems: 95,
      definitions: 1,
    ),
    'Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm': (
      theorems: 47,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Integral.Bochner.L1': (theorems: 68, definitions: 3),
    'Mathlib.MeasureTheory.Integral.CurveIntegral.Basic': (
      theorems: 65,
      definitions: 3,
    ),
    'Mathlib.MeasureTheory.Integral.FinMeasAdditive': (
      theorems: 58,
      definitions: 3,
    ),
    'Mathlib.MeasureTheory.MeasurableSpace.Basic': (
      theorems: 66,
      definitions: 1,
    ),
    // 1 refused.
    'Mathlib.MeasureTheory.Measure.FiniteMeasure': (
      theorems: 101,
      definitions: 4,
    ),
    'Mathlib.MeasureTheory.VectorMeasure.Integral': (
      theorems: 115,
      definitions: 0,
    ),
    // None refused. 92 before 0.159.0.
    'Mathlib.Probability.Independence.Conditional': (
      theorems: 96,
      definitions: 8,
    ),
    'Mathlib.Probability.Independence.Kernel.Indep': (
      theorems: 89,
      definitions: 6,
    ),
    'Mathlib.Probability.Kernel.CondDistrib': (theorems: 45, definitions: 0),
    'Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes': (
      theorems: 55,
      definitions: 5,
    ),
    'Mathlib.Probability.Martingale.Upcrossing': (theorems: 60, definitions: 5),
    'Mathlib.Probability.Moments.Covariance': (theorems: 52, definitions: 1),
    'Mathlib.Probability.Process.Adapted': (theorems: 61, definitions: 4),
    'Mathlib.Probability.Process.HittingTime': (theorems: 47, definitions: 2),
  });
}
