// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on permutations, nilpotent
/// groups, abelianizations, quotient groups and semigroups, added in 0.150.0.
void main() {
  roundTripSuite(const {
    // 1 refused.
    'Mathlib.Algebra.Group.AddChar': (theorems: 89, definitions: 3),
    'Mathlib.Algebra.Group.Semigroup': (theorems: 104, definitions: 6),
    // 6 refused.
    'Mathlib.Algebra.Group.Submonoid.Units': (theorems: 109, definitions: 6),
    'Mathlib.Algebra.Group.Subsemigroup.Operations': (
      theorems: 194,
      definitions: 2,
    ),
    // 3 refused.
    'Mathlib.GroupTheory.Abelianization.Defs': (theorems: 80, definitions: 3),
    'Mathlib.GroupTheory.ArchimedeanDensely': (theorems: 46, definitions: 0),
    // None refused. 157 before 0.152.0.
    'Mathlib.GroupTheory.Nilpotent': (theorems: 159, definitions: 8),
    'Mathlib.GroupTheory.Perm.Cycle.Type': (theorems: 82, definitions: 2),
    'Mathlib.GroupTheory.Perm.Support': (theorems: 94, definitions: 3),
    // 4 refused. 62 before 0.152.0, 64 before 0.158.0, 70 before 0.159.0.
    'Mathlib.GroupTheory.QuotientGroup.Basic': (theorems: 72, definitions: 2),
  });
}
