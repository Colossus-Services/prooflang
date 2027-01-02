// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on congruences and actions
/// of groups, localizations of monoids, reduced words, ordered monoids and
/// rings, and torsors, added in 0.151.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.Group.Pointwise.Set.Lattice': (
      theorems: 134,
      definitions: 0,
    ),
    'Mathlib.Algebra.GroupWithZero.Indicator': (theorems: 31, definitions: 0),
    // 2 refused.
    'Mathlib.Algebra.Module.Submodule.Equiv': (theorems: 27, definitions: 1),
    'Mathlib.Algebra.Order.AddGroupWithTop': (theorems: 59, definitions: 1),
    // 1 refused.
    'Mathlib.Algebra.Order.Hom.MonoidWithZero': (theorems: 48, definitions: 0),
    'Mathlib.Algebra.Order.IsBotOne': (theorems: 73, definitions: 0),
    // None refused. 80 before 0.153.0.
    'Mathlib.Algebra.Order.Monoid.Unbundled.Defs': (
      theorems: 82,
      definitions: 2,
    ),
    'Mathlib.Algebra.Order.Ring.Unbundled.Basic': (
      theorems: 118,
      definitions: 0,
    ),
    'Mathlib.Algebra.Torsor.Defs': (theorems: 62, definitions: 4),
    // 8 refused.
    'Mathlib.GroupTheory.Congruence.Defs': (theorems: 109, definitions: 6),
    'Mathlib.GroupTheory.FreeGroup.Reduce': (theorems: 120, definitions: 5),
    'Mathlib.GroupTheory.GroupAction.Basic': (theorems: 66, definitions: 0),
    'Mathlib.GroupTheory.GroupAction.ConjAct': (theorems: 37, definitions: 2),
    // 10 refused. 98 before 0.157.0, 114 before 0.159.0, 120 before 0.162.0.
    'Mathlib.GroupTheory.MonoidLocalization.Maps': (
      theorems: 124,
      definitions: 2,
    ),
  });
}
