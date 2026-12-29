// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on indicator functions,
/// opposites, free monoids, commuting and regular elements, ordered groups and
/// monoids, and subrings, added in 0.148.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.BigOperators.Group.Finset.Piecewise': (
      theorems: 86,
      definitions: 0,
    ),
    // None refused. 152 before 0.151.0.
    'Mathlib.Algebra.FreeMonoid.Basic': (theorems: 162, definitions: 10),
    'Mathlib.Algebra.Group.Action.Pointwise.Finset': (
      theorems: 89,
      definitions: 0,
    ),
    'Mathlib.Algebra.Group.Commute.Defs': (theorems: 58, definitions: 0),
    // 2 refused.
    'Mathlib.Algebra.Group.Finsupp': (theorems: 72, definitions: 0),
    'Mathlib.Algebra.Group.Pi.Lemmas': (theorems: 96, definitions: 2),
    'Mathlib.Algebra.Group.Subgroup.Finite': (theorems: 59, definitions: 0),
    // 1 refused.
    'Mathlib.Algebra.GroupWithZero.Hom': (theorems: 40, definitions: 2),
    'Mathlib.Algebra.Notation.Indicator': (theorems: 85, definitions: 2),
    'Mathlib.Algebra.Notation.Prod': (theorems: 58, definitions: 0),
    'Mathlib.Algebra.Opposites': (theorems: 80, definitions: 6),
    // 1 refused.
    'Mathlib.Algebra.Order.AbsoluteValue.Basic': (theorems: 72, definitions: 5),
    'Mathlib.Algebra.Order.Group.Synonym': (theorems: 132, definitions: 0),
    'Mathlib.Algebra.Order.GroupWithZero.Canonical': (
      theorems: 100,
      definitions: 3,
    ),
    'Mathlib.Algebra.Order.Interval.Set.Group': (theorems: 48, definitions: 0),
    'Mathlib.Algebra.Order.Monoid.Unbundled.Pow': (
      theorems: 90,
      definitions: 0,
    ),
    'Mathlib.Algebra.Order.Sub.Basic': (theorems: 34, definitions: 0),
    'Mathlib.Algebra.Regular.Basic': (theorems: 62, definitions: 0),
    'Mathlib.Algebra.Regular.SMul': (theorems: 58, definitions: 2),
    // 7 refused.
    'Mathlib.Algebra.Ring.Subring.Defs': (theorems: 60, definitions: 1),
    // 2 refused.
    'Mathlib.Basic.SetLike.Basic': (theorems: 34, definitions: 0),
  });
}
