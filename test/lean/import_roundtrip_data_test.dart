// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on countable sets, partial
/// functions, lists, finitely supported functions, squarefree numbers,
/// quadratic integers and paths in quivers, added in 0.149.0.
void main() {
  roundTripSuite(const {
    // 6 refused.
    'Mathlib.Combinatorics.Quiver.Path': (theorems: 44, definitions: 1),
    // 1 refused.
    'Mathlib.Data.ENat.Monoid': (theorems: 55, definitions: 0),
    'Mathlib.Data.Finset.Density': (theorems: 39, definitions: 1),
    'Mathlib.Data.Finset.Sigma': (theorems: 29, definitions: 0),
    // 1 refused.
    'Mathlib.Data.Finsupp.Defs': (theorems: 67, definitions: 1),
    'Mathlib.Data.Finsupp.Multiset': (theorems: 38, definitions: 0),
    'Mathlib.Data.List.Forall2': (theorems: 47, definitions: 0),
    'Mathlib.Data.List.Pairwise': (theorems: 34, definitions: 0),
    'Mathlib.Data.Matrix.Basis': (theorems: 60, definitions: 1),
    'Mathlib.Data.Multiset.Fintype': (theorems: 41, definitions: 4),
    'Mathlib.Data.Nat.Squarefree': (theorems: 38, definitions: 1),
    // 2 refused. 58 before 0.151.0, 81 before 0.152.0.
    'Mathlib.Data.PFun': (theorems: 90, definitions: 18),
    // 2 refused.
    'Mathlib.Data.Rat.Cast.Defs': (theorems: 41, definitions: 0),
    'Mathlib.Data.Set.Countable': (theorems: 61, definitions: 2),
    'Mathlib.NumberTheory.Zsqrtd.Basic': (theorems: 107, definitions: 2),
  });
}
