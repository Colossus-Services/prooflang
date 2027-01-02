// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on even numbers, signs and
/// powers of −1, units, groups with a one added, groups with a division, actions,
/// sets that are their own inverse and subsemirings under an action, added in
/// 0.162.0.
void main() {
  roundTripSuite(const {
    // None refused in these ten.
    'Mathlib.Algebra.Group.Action.Basic': (theorems: 39, definitions: 3),
    'Mathlib.Algebra.Group.DivInvMonoid': (theorems: 65, definitions: 12),
    'Mathlib.Algebra.Group.Nat.Even': (theorems: 20, definitions: 0),
    'Mathlib.Algebra.Group.Pointwise.Set.SelfInv': (
      theorems: 52,
      definitions: 0,
    ),
    'Mathlib.Algebra.Group.WithOne.Defs': (theorems: 40, definitions: 6),
    'Mathlib.Algebra.GroupWithZero.ProdHom': (theorems: 20, definitions: 4),
    'Mathlib.Algebra.Ring.NegOnePow': (theorems: 20, definitions: 1),
    'Mathlib.Algebra.Ring.Subsemiring.Pointwise': (
      theorems: 22,
      definitions: 0,
    ),
    'Mathlib.Algebra.Ring.Units': (theorems: 20, definitions: 0),
    'Mathlib.Basic.Sign.Basic': (theorems: 22, definitions: 0),
  });
}
