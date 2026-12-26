// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on subgroups and
/// submonoids, whose `∈` is through Mathlib's `SetLike`, added in 0.135.0.
void main() {
  roundTripSuite(const {
    // 2 refused: `Subgroup.mk.sizeOf_spec` and its additive form. 141 before
    // 0.139.0, without arithmetic at the subgroup's own instance; 150 before
    // 0.140.0 (`HasMemOrInvMem`'s, `SubgroupClass.inclusion`'s).
    'Mathlib.Algebra.Group.Subgroup.Defs': (theorems: 167, definitions: 2),
    'Mathlib.Algebra.Group.Subgroup.Basic': (theorems: 290, definitions: 7),
    // 4 refused: `topEquiv`'s equations. 155 before 0.140.0, without
    // `closure_induction` and its form for two elements.
    'Mathlib.Algebra.Group.Subgroup.Lattice': (theorems: 159, definitions: 2),
    // 6 refused: equations of equivalences between submonoids.
    'Mathlib.Algebra.Group.Submonoid.Operations': (
      theorems: 330,
      definitions: 5,
    ),
    // 12 refused, where `x ∈ powers a` reads as `∃ n, a ^ n = x`. 360 before
    // 0.136.0, without its casts and `|x|`.
    'Mathlib.GroupTheory.OrderOfElement': (theorems: 369, definitions: 8),
    'Mathlib.GroupTheory.Index': (theorems: 291, definitions: 6),
  });
}
