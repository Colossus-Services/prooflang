// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on measure theory and on
/// graphs, added in 0.141.0.
void main() {
  roundTripSuite(const {
    'Mathlib.MeasureTheory.MeasurableSpace.Defs': (
      theorems: 93,
      definitions: 1,
    ),
    // None refused. 196 before 0.159.0: `comap_le_comap_pi` and
    // `comap_process_pi` are at an `inferInstance`.
    'Mathlib.MeasureTheory.MeasurableSpace.Constructions': (
      theorems: 198,
      definitions: 4,
    ),
    'Mathlib.MeasureTheory.OuterMeasure.AE': (theorems: 61, definitions: 0),
    'Mathlib.MeasureTheory.Measure.Restrict': (theorems: 174, definitions: 0),
    'Mathlib.Combinatorics.SimpleGraph.Basic': (theorems: 187, definitions: 7),
  });
}
