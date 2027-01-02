// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on subgroups, opposite and
/// cyclic ones among them, solvable groups, the transfer, fixed points of an
/// action, and even and odd functions, added in 0.158.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Algebra.Group.EvenFunction': (theorems: 24, definitions: 2),
    // None refused.
    'Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas': (
      theorems: 58,
      definitions: 0,
    ),
    // 4 refused.
    'Mathlib.Algebra.Group.Subgroup.ZPowers.Basic': (
      theorems: 41,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.Algebra.GroupWithZero.Submonoid.Pointwise': (
      theorems: 25,
      definitions: 0,
    ),
    // 2 refused.
    'Mathlib.Algebra.Module.Submodule.RestrictScalars': (
      theorems: 27,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.Algebra.Order.Group.Unbundled.Int': (theorems: 27, definitions: 0),
    // None refused.
    'Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags': (
      theorems: 34,
      definitions: 2,
    ),
    // 4 refused.
    'Mathlib.Algebra.Star.Module': (theorems: 30, definitions: 0),
    // None refused.
    'Mathlib.GroupTheory.GroupAction.FixedPoints': (
      theorems: 47,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.GroupTheory.Solvable': (theorems: 74, definitions: 2),
    // 3 refused.
    'Mathlib.GroupTheory.Transfer': (theorems: 27, definitions: 2),
    // None refused. 19 before 0.160.0.
    'Mathlib.RepresentationTheory.Action': (theorems: 30, definitions: 0),
  });
}
