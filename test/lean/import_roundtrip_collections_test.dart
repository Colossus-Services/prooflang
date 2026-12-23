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
    'Mathlib.Order.Filter.Basic': (theorems: 335, definitions: 0),
    // 6 refused: `Finset.cons` and `disjUnion`. 128 before 0.135.0:
    // `toFinset` of a list's or a multiset's `∩` and `∪`; 132 before 0.136.0,
    // without `filter_notMem_eq_sdiff`.
    'Mathlib.Data.Finset.Basic': (theorems: 133, definitions: 1),
    // 7 refused, `Finset.cons`'s.
    'Mathlib.Data.Finset.Insert': (theorems: 122, definitions: 1),
    // 3 refused: `exists_of_one_lt_card_pi` and the equations of the
    // downward strong induction.
    'Mathlib.Data.Finset.Card': (theorems: 152, definitions: 3),
    // 12 refused, 11 of them about `l[i]`, `l[i]?` or `l[i]!`.
    'Mathlib.Data.List.Basic': (theorems: 212, definitions: 0),
  });
}
