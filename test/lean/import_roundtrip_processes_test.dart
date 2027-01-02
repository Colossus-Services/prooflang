// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on measures and simple
/// functions, conditional expectation and probability, filtrations and
/// stopping times, added in 0.151.0.
void main() {
  roundTripSuite(const {
    'Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic': (
      theorems: 39,
      definitions: 0,
    ),
    // 1 refused. 27 before 0.152.0.
    'Mathlib.MeasureTheory.Function.Holder': (theorems: 28, definitions: 0),
    'Mathlib.MeasureTheory.Function.SimpleFunc': (
      theorems: 192,
      definitions: 12,
    ),
    'Mathlib.MeasureTheory.Group.Measure': (theorems: 175, definitions: 2),
    'Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic': (
      theorems: 31,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.MeasureTheory.Measure.AddContent': (theorems: 42, definitions: 2),
    'Mathlib.MeasureTheory.Measure.CompleteLattice': (
      theorems: 23,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Measure.Dirac.Basic': (theorems: 39, definitions: 0),
    'Mathlib.MeasureTheory.Measure.GiryMonad': (theorems: 50, definitions: 1),
    // 2 refused.
    'Mathlib.MeasureTheory.Measure.MeasureSpaceDef': (
      theorems: 68,
      definitions: 4,
    ),
    'Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass': (
      theorems: 30,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Measure.Typeclasses.SFinite': (
      theorems: 70,
      definitions: 2,
    ),
    'Mathlib.Probability.ConditionalProbability': (
      theorems: 26,
      definitions: 0,
    ),
    'Mathlib.Probability.Kernel.Composition.Comp': (
      theorems: 33,
      definitions: 0,
    ),
    // 1 refused. 41 before 0.159.0.
    'Mathlib.Probability.Process.Filtration': (theorems: 42, definitions: 0),
    'Mathlib.Probability.Process.Stopping': (theorems: 142, definitions: 2),
  });
}
