// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on multisets, on the size
/// of a set and on finite sets' images under two arguments, added in 0.135.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Data.Multiset.ZeroCons': (theorems: 99, definitions: 2),
    'Mathlib.Data.Multiset.AddSub': (theorems: 83, definitions: 0),
    'Mathlib.Data.Multiset.MapFold': (theorems: 77, definitions: 0),
    'Mathlib.Data.Multiset.UnionInter': (theorems: 73, definitions: 1),
    'Mathlib.Data.Multiset.Filter': (theorems: 74, definitions: 0),
    // None refused. 68 before 0.153.0, without `fold_bind`: `Std.Commutative` was
    // no class.
    'Mathlib.Data.Multiset.Bind': (theorems: 69, definitions: 4),
    // None refused. 261 before 0.136.0, without a natural number read as one
    // of `ℕ∞`.
    'Mathlib.Data.Set.Card': (theorems: 280, definitions: 2),
    'Mathlib.Data.Finset.Sups': (theorems: 178, definitions: 3),
    'Mathlib.Data.Finset.NAry': (theorems: 96, definitions: 1),
  });
}
