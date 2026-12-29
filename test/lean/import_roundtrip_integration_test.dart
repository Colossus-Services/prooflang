// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on integration,
/// probability, inner products, orders and combinatorics added in 0.143.0.
void main() {
  roundTripSuite(const {
    // None refused, but for the modules that say otherwise.
    'Mathlib.MeasureTheory.Integral.Lebesgue.Basic': (
      theorems: 104,
      definitions: 1,
    ),
    // 2 refused, which read back with another meaning. 132 before 0.152.0,
    // without a sum, a difference and an opposite of functions, applied.
    'Mathlib.MeasureTheory.Integral.Bochner.Basic': (
      theorems: 135,
      definitions: 1,
    ),
    'Mathlib.MeasureTheory.Function.L1Space.Integrable': (
      theorems: 192,
      definitions: 1,
    ),
    'Mathlib.Probability.Independence.Basic': (theorems: 172, definitions: 8),
    'Mathlib.Analysis.InnerProductSpace.Basic': (theorems: 157, definitions: 1),
    'Mathlib.Analysis.Calculus.MeanValue': (theorems: 68, definitions: 0),
    'Mathlib.Order.Ideal': (theorems: 90, definitions: 2),
    'Mathlib.Order.Zorn': (theorems: 20, definitions: 0),
    // 5 refused: `edgeSetEquivSigmaConnectedComponent_apply`, at an
    // eliminator, and 4 that read back with another meaning.
    'Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected': (
      theorems: 162,
      definitions: 5,
    ),
    // 1 refused. 103 before 0.147.0, without the definitions that leave an
    // instance to search unfolded.
    'Mathlib.Combinatorics.Enumerative.Composition': (
      theorems: 122,
      definitions: 9,
    ),
  });
}
