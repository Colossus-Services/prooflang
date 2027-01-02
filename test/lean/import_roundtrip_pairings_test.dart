// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the pairing of natural
/// numbers, tuples of a given sum, multiplicities in factorials, Stirling
/// numbers, commensurable subgroups, cosets, maps of congruences, permutations of
/// a finite type, Gauss sums and the discriminant of a number field, added in
/// 0.162.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Combinatorics.Enumerative.Stirling': (
      theorems: 21,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.Data.Fin.Tuple.NatAntidiagonal': (theorems: 23, definitions: 2),
    // None refused.
    'Mathlib.Data.Nat.Multiplicity': (theorems: 21, definitions: 0),
    // None refused.
    'Mathlib.Data.Nat.Pairing': (theorems: 24, definitions: 2),
    // None refused.
    'Mathlib.GroupTheory.Commensurable': (theorems: 33, definitions: 3),
    // 6 refused.
    'Mathlib.GroupTheory.Congruence.Hom': (theorems: 42, definitions: 2),
    // None refused.
    'Mathlib.GroupTheory.Coset.Defs': (theorems: 44, definitions: 0),
    // None refused.
    'Mathlib.GroupTheory.Perm.Finite': (theorems: 21, definitions: 0),
    // None refused.
    'Mathlib.NumberTheory.GaussSum': (theorems: 20, definitions: 1),
    // None refused.
    'Mathlib.NumberTheory.NumberField.Discriminant.Basic': (
      theorems: 21,
      definitions: 1,
    ),
  });
}
