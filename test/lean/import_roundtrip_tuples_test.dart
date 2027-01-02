// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on sorted and symmetric
/// tuples, lists, sums of finite sets, powersets, sequences, rational numbers
/// and bits, added in 0.152.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Data.DFinsupp.Order': (theorems: 33, definitions: 0),
    'Mathlib.Data.Fin.Tuple.Sort': (theorems: 33, definitions: 3),
    // None refused. 63 before 0.153.0.
    'Mathlib.Data.Finset.Sum': (theorems: 64, definitions: 0),
    'Mathlib.Data.List.Lattice': (theorems: 54, definitions: 0),
    'Mathlib.Data.List.MinMax': (theorems: 81, definitions: 6),
    'Mathlib.Data.List.Sigma': (theorems: 105, definitions: 6),
    'Mathlib.Data.Multiset.Powerset': (theorems: 54, definitions: 3),
    // 2 refused.
    'Mathlib.Data.Nat.Bits': (theorems: 41, definitions: 5),
    // 5 refused. 38 before 0.155.0.
    'Mathlib.Data.Nat.Init': (theorems: 43, definitions: 2),
    'Mathlib.Data.PNat.Prime': (theorems: 47, definitions: 3),
    'Mathlib.Data.Rat.Defs': (theorems: 51, definitions: 1),
    'Mathlib.Data.Seq.Defs': (theorems: 58, definitions: 19),
    'Mathlib.Data.Set.Sigma': (theorems: 56, definitions: 1),
    // 3 refused.
    'Mathlib.Data.Sym.Basic': (theorems: 81, definitions: 8),
    'Mathlib.Logic.Function.Const': (theorems: 56, definitions: 2),
  });
}
