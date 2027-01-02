// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on conditional expectations,
/// convex functions of integrals, continuous functions in `Lᵖ`, modules of
/// measures, the Hahn decomposition, independence by characteristic functions,
/// the Borel–Cantelli lemma for martingales, Birkhoff averages and fixed points,
/// added in 0.160.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Analysis.Convex.Integral': (theorems: 22, definitions: 0),
    // None refused.
    'Mathlib.Analysis.Normed.Order.UpperLower': (theorems: 34, definitions: 0),
    // None refused.
    'Mathlib.Dynamics.BirkhoffSum.Average': (theorems: 26, definitions: 1),
    // None refused.
    'Mathlib.Dynamics.FixedPoints.Basic': (theorems: 22, definitions: 0),
    // None refused.
    'Mathlib.MeasureTheory.Function.ConditionalExpectation.Real': (
      theorems: 22,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions': (
      theorems: 23,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.MeasureTheory.Measure.Module': (theorems: 29, definitions: 1),
    // None refused.
    'Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn': (
      theorems: 6,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.Probability.Independence.CharacteristicFunction': (
      theorems: 22,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.Probability.Martingale.BorelCantelli': (
      theorems: 22,
      definitions: 3,
    ),
  });
}
