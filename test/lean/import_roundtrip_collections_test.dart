// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the filter, finite set and list
/// modules, added in 0.130.0.
void main() {
  roundTripSuite(const {
    // None refused: `s ∈ f` at a filter, and filters at any universe.
    'Mathlib.Order.Filter.Basic': (theorems: 335, definitions: 1),
    // None refused. 128 before 0.135.0: `toFinset` of a list's or a multiset's
    // `∩` and `∪`; 132 before 0.136.0, without `filter_notMem_eq_sdiff`; 133
    // before 0.137.0; 136 before 0.140.0, without `Finset.cons`'s.
    'Mathlib.Data.Finset.Basic': (theorems: 137, definitions: 1),
    // 1 refused, `Finset.cons`'s. 122 before 0.137.0.
    'Mathlib.Data.Finset.Insert': (theorems: 125, definitions: 2),
    // 1 refused: `exists_of_one_lt_card_pi`. 152 before 0.144.0, without the
    // equations of the downward strong induction.
    'Mathlib.Data.Finset.Card': (theorems: 154, definitions: 3),
    // None refused. 212 before 0.140.0, without `l[i]`, `l[i]?` and `l[i]!`;
    // 222 before 0.148.0.
    'Mathlib.Data.List.Basic': (theorems: 223, definitions: 0),
  });
}
