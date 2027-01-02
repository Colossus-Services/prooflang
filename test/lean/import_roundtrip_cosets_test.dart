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
    // None refused. 178 before 0.162.0.
    'Mathlib.Algebra.Group.Equiv.Defs': (theorems: 180, definitions: 8),
    // 6 refused.
    'Mathlib.Algebra.Group.Units.Defs': (theorems: 162, definitions: 8),
    // 2 refused, which read back with another meaning. 85 before 0.139.0,
    // without a submonoid's own `*` and `1`, built from the submonoid; 100
    // before 0.146.0, with a definition of the module under two names.
    'Mathlib.Algebra.Group.Submonoid.Defs': (theorems: 106, definitions: 6),
    // None refused. 61 before 0.140.0, without a proof of `s ⊆ t` applied to
    // one of `x ∈ s` (`Submonoid.closure_induction`); 65 before 0.146.0, as
    // `Submonoid.Defs`.
    'Mathlib.Algebra.Group.Submonoid.Basic': (theorems: 69, definitions: 2),
    // None refused in these two.
    'Mathlib.Algebra.Group.Prod': (theorems: 130, definitions: 8),
    'Mathlib.Algebra.GroupWithZero.Units.Basic': (
      theorems: 115,
      definitions: 2,
    ),
    // 1 refused.
    'Mathlib.Algebra.BigOperators.Group.Finset.Defs': (
      theorems: 122,
      definitions: 2,
    ),
    // 2 refused. 89 before 0.139.0, without a quotient group's own `*` and
    // `1`.
    'Mathlib.GroupTheory.QuotientGroup.Defs': (theorems: 107, definitions: 0),
    // 4 refused. 86 before 0.158.0, without a coset space as the `Quotient` it
    // unfolds to.
    'Mathlib.GroupTheory.Coset.Basic': (theorems: 96, definitions: 8),
    // None refused.
    'Mathlib.LinearAlgebra.BilinearMap': (theorems: 68, definitions: 3),
  });
}
