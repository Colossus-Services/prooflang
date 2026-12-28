// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the first modules on categories,
/// added in 0.143.0. Those of 0.144.0 are in
/// `import_roundtrip_limits_test.dart`.
///
/// Since 0.144.0 an arrow `F ⟶ G` between functors is read as a natural
/// transformation, and `(F ⋙ G).obj X` as `G.obj (F.obj X)`, as Lean unfolds
/// them. Most of what is still refused reads back with another meaning.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.CategoryTheory.Category.Basic': (theorems: 34, definitions: 0),
    'Mathlib.CategoryTheory.NatTrans': (theorems: 12, definitions: 0),
    'Mathlib.CategoryTheory.Iso': (theorems: 129, definitions: 3),
    'Mathlib.CategoryTheory.EpiMono': (theorems: 60, definitions: 2),
    // None refused. 12 before 0.144.0, 17 before 0.147.0.
    'Mathlib.CategoryTheory.Functor.Basic': (theorems: 18, definitions: 1),
    // None refused. 7 before 0.144.0.
    'Mathlib.CategoryTheory.NatIso': (theorems: 59, definitions: 0),
    // 21 refused. 18 before 0.144.0, 129 before 0.145.0, 140 before 0.147.0.
    'Mathlib.CategoryTheory.Equivalence': (theorems: 147, definitions: 11),
    // 37 refused. 107 before 0.144.0, 154 before 0.148.0.
    'Mathlib.CategoryTheory.Opposites': (theorems: 156, definitions: 9),
    // 36 refused. 33 before 0.144.0, 64 before 0.148.0.
    'Mathlib.CategoryTheory.Products.Basic': (theorems: 66, definitions: 4),
    // 59 refused. 50 before 0.144.0, 83 before 0.147.0, 89 before 0.148.0.
    'Mathlib.CategoryTheory.Yoneda': (theorems: 96, definitions: 18),
    // 7 refused. 43 before 0.144.0.
    'Mathlib.CategoryTheory.Adjunction.Basic': (theorems: 123, definitions: 2),
    // 152 refused. 78 before 0.144.0, 146 before 0.147.0.
    'Mathlib.CategoryTheory.Limits.Cones': (theorems: 184, definitions: 14),
  });
}
