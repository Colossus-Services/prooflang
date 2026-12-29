// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on complete lattices,
/// partial suprema, independence, germs along filters, intervals and directed
/// systems, added in 0.151.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Order.CompactlyGenerated.Basic': (theorems: 74, definitions: 3),
    // 1 refused.
    'Mathlib.Order.CompleteBooleanAlgebra': (theorems: 108, definitions: 1),
    // 6 refused.
    'Mathlib.Order.CompleteLatticeIntervals': (theorems: 22, definitions: 1),
    'Mathlib.Order.ConditionallyCompleteLattice.Finset': (
      theorems: 61,
      definitions: 0,
    ),
    'Mathlib.Order.ConditionallyCompletePartialOrder.Indexed': (
      theorems: 57,
      definitions: 0,
    ),
    'Mathlib.Order.Defs.PartialOrder': (theorems: 55, definitions: 2),
    // 6 refused.
    'Mathlib.Order.DirectedInverseSystem': (theorems: 42, definitions: 3),
    'Mathlib.Order.Filter.AtTopBot.Group': (theorems: 50, definitions: 0),
    'Mathlib.Order.Filter.Germ.Basic': (theorems: 74, definitions: 6),
    'Mathlib.Order.Filter.SmallSets': (theorems: 35, definitions: 1),
    'Mathlib.Order.Interval.Set.Monotone': (theorems: 43, definitions: 0),
    'Mathlib.Order.Interval.Set.ProjIcc': (theorems: 67, definitions: 5),
    'Mathlib.Order.PartialSups': (theorems: 32, definitions: 0),
    'Mathlib.Order.SuccPred.LinearLocallyFinite': (
      theorems: 33,
      definitions: 2,
    ),
    'Mathlib.Order.SupIndep': (theorems: 69, definitions: 3),
  });
}
