// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the Kullback–Leibler
/// divergence, vector measures and their Lebesgue decomposition, Carathéodory's
/// criterion, the counting measure, inequalities between means, independent
/// processes, their limits and analytic moment generating functions, added in
/// 0.157.0.
void main() {
  roundTripSuite(const {
    'Mathlib.InformationTheory.KullbackLeibler.Basic': (
      theorems: 27,
      definitions: 1,
    ),
    // 4 refused.
    'Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable': (
      theorems: 25,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Function.LpSeminorm.Defs': (
      theorems: 33,
      definitions: 6,
    ),
    'Mathlib.MeasureTheory.Integral.MeanInequalities': (
      theorems: 18,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Measure.Count': (theorems: 29, definitions: 1),
    'Mathlib.MeasureTheory.OuterMeasure.Caratheodory': (
      theorems: 30,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.VectorMeasure.Basic': (theorems: 44, definitions: 1),
    'Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue': (
      theorems: 33,
      definitions: 1,
    ),
    'Mathlib.Probability.Independence.Process.Basic': (
      theorems: 26,
      definitions: 0,
    ),
    'Mathlib.Probability.Kernel.Disintegration.Integral': (
      theorems: 27,
      definitions: 0,
    ),
    'Mathlib.Probability.Moments.MGFAnalytic': (theorems: 27, definitions: 0),
    'Mathlib.Probability.Process.LimitProcess': (theorems: 49, definitions: 2),
  });
}
