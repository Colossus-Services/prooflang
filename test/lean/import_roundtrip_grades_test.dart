// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on graded orders, irreducible
/// elements, iterates of monotone maps, principal upper and lower sets, intervals
/// by successors, automorphisms of orders, powers in ordered fields, the order of
/// the rationals, and intervals and slices of finite sets, added in 0.160.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Algebra.Order.Field.Power': (theorems: 23, definitions: 0),
    // None refused.
    'Mathlib.Algebra.Order.Group.End': (theorems: 22, definitions: 0),
    // 2 refused.
    'Mathlib.Algebra.Order.Ring.Unbundled.Rat': (theorems: 20, definitions: 1),
    // None refused.
    'Mathlib.Data.Finset.Interval': (theorems: 22, definitions: 0),
    // None refused.
    'Mathlib.Data.Finset.Slice': (theorems: 24, definitions: 2),
    // None refused.
    'Mathlib.Order.Grade': (theorems: 31, definitions: 2),
    // None refused.
    'Mathlib.Order.Interval.Set.SuccPred': (theorems: 45, definitions: 0),
    // None refused.
    'Mathlib.Order.Irreducible': (theorems: 54, definitions: 4),
    // None refused.
    'Mathlib.Order.Iterate': (theorems: 25, definitions: 0),
    // None refused.
    'Mathlib.Order.UpperLower.Principal': (theorems: 44, definitions: 4),
  });
}
