// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on Archimedean classes,
/// floors, averages of finite sums, intervals and ω-complete orders, added in
/// 0.152.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.BigOperators.Expect': (theorems: 61, definitions: 1),
    'Mathlib.Algebra.Order.Archimedean.Class': (theorems: 180, definitions: 10),
    // 2 refused.
    'Mathlib.Algebra.Order.Floor.Defs': (theorems: 49, definitions: 5),
    'Mathlib.Algebra.Order.GroupWithZero.Defs': (theorems: 99, definitions: 0),
    'Mathlib.Algebra.Order.Interval.Set.Instances': (
      theorems: 50,
      definitions: 2,
    ),
    'Mathlib.Order.Filter.AtTopBot.Archimedean': (theorems: 37, definitions: 0),
    'Mathlib.Order.Interval.Basic': (theorems: 80, definitions: 6),
    'Mathlib.Order.Interval.Set.Disjoint': (theorems: 65, definitions: 0),
    // 3 refused.
    'Mathlib.Order.OmegaCompletePartialOrder': (theorems: 108, definitions: 6),
  });
}
