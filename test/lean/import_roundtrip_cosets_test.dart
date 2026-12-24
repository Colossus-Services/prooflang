// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on isomorphisms and
/// products of groups, units, submonoids, cosets and quotient groups, on
/// bilinear maps and on the definition of a big operator, added in 0.138.0.
/// Those on subgroups are in `import_roundtrip_groups_test.dart`: test files
/// run in parallel.
void main() {
  roundTripSuite(const {
    // 2 refused.
    'Mathlib.Algebra.Group.Equiv.Defs': (theorems: 178, definitions: 6),
    // 6 refused.
    'Mathlib.Algebra.Group.Units.Defs': (theorems: 162, definitions: 8),
    // 12 refused, which read back with another meaning. 85 before 0.139.0,
    // without a submonoid's own `*` and `1`, built from the submonoid.
    'Mathlib.Algebra.Group.Submonoid.Defs': (theorems: 96, definitions: 4),
    // 8 refused, 4 of them with a proof of `s ⊆ t` applied to one of `x ∈
    // s` (`Submonoid.closure_induction`).
    'Mathlib.Algebra.Group.Submonoid.Basic': (theorems: 61, definitions: 2),
    // None refused.
    'Mathlib.Algebra.Group.Prod': (theorems: 130, definitions: 8),
    // 1 refused.
    'Mathlib.Algebra.GroupWithZero.Units.Basic': (
      theorems: 114,
      definitions: 1,
    ),
    // 1 refused.
    'Mathlib.Algebra.BigOperators.Group.Finset.Defs': (
      theorems: 122,
      definitions: 4,
    ),
    // 2 refused. 89 before 0.139.0, without a quotient group's own `*` and
    // `1`.
    'Mathlib.GroupTheory.QuotientGroup.Defs': (theorems: 107, definitions: 0),
    // 18 refused: a coset space as the `Quotient` it unfolds to.
    'Mathlib.GroupTheory.Coset.Basic': (theorems: 86, definitions: 8),
    // 2 refused.
    'Mathlib.LinearAlgebra.BilinearMap': (theorems: 66, definitions: 2),
  });
}
