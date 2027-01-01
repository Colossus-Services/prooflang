// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the centering of a
/// process, trajectories of kernels, Vitali families, likelihood ratios, sums
/// and disjointness of measures, and Euclidean volume, added in 0.158.0.
void main() {
  roundTripSuite(const {
    // 4 refused.
    'Mathlib.Geometry.Euclidean.Volume.Measure': (theorems: 22, definitions: 0),
    // None refused.
    'Mathlib.MeasureTheory.Covering.VitaliFamily': (
      theorems: 33,
      definitions: 4,
    ),
    // None refused.
    'Mathlib.MeasureTheory.Function.AEEqOfIntegral': (
      theorems: 24,
      definitions: 0,
    ),
    // 4 refused.
    'Mathlib.MeasureTheory.Group.MeasurableEquiv': (
      theorems: 42,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.MeasureTheory.Measure.AEDisjoint': (theorems: 32, definitions: 1),
    // None refused.
    'Mathlib.MeasureTheory.Measure.LogLikelihoodRatio': (
      theorems: 25,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.MeasureTheory.Measure.Sum': (theorems: 24, definitions: 0),
    // None refused.
    'Mathlib.MeasureTheory.VectorMeasure.Relations': (
      theorems: 24,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj': (
      theorems: 24,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.Probability.Martingale.Centering': (theorems: 25, definitions: 2),
  });
}
