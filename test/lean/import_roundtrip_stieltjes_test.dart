// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on Stieltjes, Hausdorff and
/// product measures, supports, the Lévy–Prokhorov metric and Polish spaces,
/// added in 0.152.0.
void main() {
  roundTripSuite(const {
    'Mathlib.MeasureTheory.Constructions.BorelSpace.Real': (
      theorems: 63,
      definitions: 0,
    ),
    // 5 refused.
    'Mathlib.MeasureTheory.Constructions.Pi': (theorems: 103, definitions: 5),
    // None refused. 65 before 0.162.0.
    'Mathlib.MeasureTheory.Constructions.Polish.Basic': (
      theorems: 68,
      definitions: 3,
    ),
    // 1 refused.
    'Mathlib.MeasureTheory.Measure.AEMeasurable': (
      theorems: 80,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Measure.Basic': (theorems: 76, definitions: 0),
    'Mathlib.MeasureTheory.Measure.Hausdorff': (theorems: 75, definitions: 5),
    // None refused. 37 before 0.159.0.
    'Mathlib.MeasureTheory.Measure.LevyProkhorovMetric': (
      theorems: 39,
      definitions: 2,
    ),
    'Mathlib.MeasureTheory.Measure.Real': (theorems: 87, definitions: 0),
    'Mathlib.MeasureTheory.Measure.Stieltjes': (theorems: 67, definitions: 4),
    'Mathlib.MeasureTheory.Measure.Support': (theorems: 37, definitions: 1),
    'Mathlib.MeasureTheory.SetSemiring': (theorems: 56, definitions: 1),
  });
}
