// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on digits, bitwise
/// operations, binary integers, the `n`th number with a property, cycles and
/// permutations of lists, size-balanced trees, computations, suprema of
/// families of sets and vectors of types, added in 0.154.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Data.Int.Bitwise': (theorems: 51, definitions: 2),
    // 2 refused.
    'Mathlib.Data.List.Cycle': (theorems: 110, definitions: 5),
    'Mathlib.Data.List.Permutation': (theorems: 53, definitions: 0),
    'Mathlib.Data.Nat.Digits.Defs': (theorems: 61, definitions: 1),
    'Mathlib.Data.Nat.Nth': (theorems: 78, definitions: 1),
    // None refused. 74 before 0.162.0, without casts into it.
    'Mathlib.Data.Num.ZNum': (theorems: 83, definitions: 0),
    'Mathlib.Data.Ordmap.Invariants': (theorems: 113, definitions: 7),
    'Mathlib.Data.Seq.Computation': (theorems: 141, definitions: 11),
    'Mathlib.Data.Set.Sups': (theorems: 80, definitions: 0),
    // 19 refused.
    'Mathlib.Data.TypeVec': (theorems: 51, definitions: 11),
  });
}
