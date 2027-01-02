// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on units, divisibility,
/// centralizers, functions to a monoid and products of them, and complete
/// ordered fields, added in 0.159.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Algebra.BigOperators.Pi': (theorems: 42, definitions: 0),
    // None refused.
    'Mathlib.Algebra.Group.Commute.Units': (theorems: 49, definitions: 0),
    // None refused.
    'Mathlib.Algebra.Group.Units.Equiv': (theorems: 62, definitions: 8),
    // None refused.
    'Mathlib.Algebra.GroupWithZero.Divisibility': (
      theorems: 25,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.Algebra.GroupWithZero.Subgroup': (theorems: 24, definitions: 0),
    // None refused.
    'Mathlib.Algebra.Module.Basic': (theorems: 22, definitions: 0),
    // None refused.
    'Mathlib.Algebra.Notation.Pi.Defs': (theorems: 48, definitions: 0),
    // None refused.
    'Mathlib.Algebra.Order.BigOperators.Group.Multiset': (
      theorems: 44,
      definitions: 0,
    ),
    // None refused. 25 before 0.162.0.
    'Mathlib.Algebra.Order.CompleteField': (theorems: 26, definitions: 2),
    // None refused.
    'Mathlib.Algebra.Star.Conjneg': (theorems: 24, definitions: 2),
    // None refused.
    'Mathlib.Algebra.Star.Pointwise': (theorems: 25, definitions: 0),
    // None refused.
    'Mathlib.GroupTheory.Subgroup.Centralizer': (theorems: 54, definitions: 0),
  });
}
