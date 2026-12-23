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
    // 28 refused: arithmetic at the subgroup's own instance (`coe_mul`, 14)
    // or where two instances may provide it (2), and 12 that read back with
    // another meaning (`HasMemOrInvMem`'s, `SubgroupClass.inclusion`'s).
    'Mathlib.Algebra.Group.Subgroup.Defs': (theorems: 141, definitions: 2),
    'Mathlib.Algebra.Group.Subgroup.Basic': (theorems: 290, definitions: 7),
    // 8 refused: `closure_induction`, its form for two elements, and
    // `topEquiv`'s equations.
    'Mathlib.Algebra.Group.Subgroup.Lattice': (theorems: 155, definitions: 2),
    // 6 refused: equations of equivalences between submonoids.
    'Mathlib.Algebra.Group.Submonoid.Operations': (
      theorems: 330,
      definitions: 5,
    ),
    // 25 refused: 13 where `x ∈ powers a` reads as `∃ n, a ^ n = x`, 7 at an
    // instance that search does not find or that is built from the arguments,
    // 3 at a number read as one of any ring, and `|x|` (2).
    'Mathlib.GroupTheory.OrderOfElement': (theorems: 360, definitions: 5),
    'Mathlib.GroupTheory.Index': (theorems: 291, definitions: 6),
  });
}
