// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on lists, on the size of
/// a finite type and on filters' extrema and bounds, added in 0.134.0.
void main() {
  roundTripSuite(const {
    // 2 refused: a local applied to an implicit argument alone, and
    // `Fin.cast_eq_cast'`. 87 before 0.136.0: `\` beside a `Fintype`.
    'Mathlib.Data.Fintype.Card': (theorems: 89, definitions: 4),
    // Its theorems are named `infix`, `prefix` and `suffix`, words of Lean's.
    // 2 refused: an element at an index, and an iterate.
    'Mathlib.Data.List.Chain': (theorems: 82, definitions: 0),
    // 4 refused, about an element at an index and a list's tail. 71 before
    // 0.135.0: `∪` and `∩` of lists.
    'Mathlib.Data.List.Nodup': (theorems: 73, definitions: 0),
    // 8 refused, about an element at an index and the empty list.
    'Mathlib.Data.List.Rotate': (theorems: 88, definitions: 0),
    'Mathlib.Order.Filter.Extr': (theorems: 155, definitions: 6),
    // None refused. 104 before 0.136.0, without `|x|`; 105 before 0.139.0,
    // without `+` and `0` where two instances may provide them.
    'Mathlib.Order.Filter.IsBounded': (theorems: 111, definitions: 0),
    'Mathlib.Order.Filter.Lift': (theorems: 71, definitions: 0),
  });
}
