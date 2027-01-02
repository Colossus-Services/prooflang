// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the order, products and
/// variation of vector measures, differentiation of measures, absolute
/// continuity, convergence in measure, outer measures, conditional expectation,
/// the risk of an estimator and probability mass functions, added in 0.156.0.
void main() {
  roundTripSuite(const {
    'Mathlib.MeasureTheory.Covering.Differentiation': (
      theorems: 33,
      definitions: 2,
    ),
    'Mathlib.MeasureTheory.Function.AbsolutelyContinuous': (
      theorems: 36,
      definitions: 3,
    ),
    'Mathlib.MeasureTheory.Function.ConditionalLExpectation': (
      theorems: 30,
      definitions: 1,
    ),
    'Mathlib.MeasureTheory.Function.ConvergenceInMeasure': (
      theorems: 36,
      definitions: 2,
    ),
    'Mathlib.MeasureTheory.Integral.Lebesgue.Countable': (
      theorems: 31,
      definitions: 0,
    ),
    // 1 refused. 34 before 0.159.0.
    'Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated': (
      theorems: 35,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Measure.AbsolutelyContinuous': (
      theorems: 39,
      definitions: 1,
    ),
    'Mathlib.MeasureTheory.OuterMeasure.Basic': (theorems: 33, definitions: 0),
    'Mathlib.MeasureTheory.VectorMeasure.BoundedVariation': (
      theorems: 27,
      definitions: 0,
    ),
    // 2 refused.
    'Mathlib.MeasureTheory.VectorMeasure.Order': (theorems: 32, definitions: 0),
    'Mathlib.MeasureTheory.VectorMeasure.Prod': (theorems: 32, definitions: 0),
    'Mathlib.Probability.Decision.Risk.Basic': (theorems: 29, definitions: 0),
    'Mathlib.Probability.Independence.Integration': (
      theorems: 31,
      definitions: 0,
    ),
    'Mathlib.Probability.Kernel.Condexp': (theorems: 29, definitions: 0),
    // 4 refused.
    'Mathlib.Probability.ProbabilityMassFunction.Monad': (
      theorems: 26,
      definitions: 0,
    ),
  });
}
