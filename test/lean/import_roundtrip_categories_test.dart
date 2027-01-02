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
    // 4 refused. 18 before 0.144.0, 129 before 0.145.0, 140 before 0.147.0,
    // 147 before 0.149.0.
    'Mathlib.CategoryTheory.Equivalence': (theorems: 164, definitions: 11),
    // None refused. 107 before 0.144.0, 154 before 0.148.0, 156 before 0.149.0.
    'Mathlib.CategoryTheory.Opposites': (theorems: 191, definitions: 14),
    // 4 refused. 33 before 0.144.0, 64 before 0.148.0, 66 before 0.149.0, 78
    // before 0.150.0, 86 before 0.159.0.
    'Mathlib.CategoryTheory.Products.Basic': (theorems: 96, definitions: 6),
    // 10 refused. 50 before 0.144.0, 83 before 0.147.0, 89 before 0.148.0,
    // 96 before 0.149.0, 123 before 0.150.0, 130 before 0.152.0, 136 before
    // 0.154.0.
    'Mathlib.CategoryTheory.Yoneda': (theorems: 139, definitions: 21),
    // None refused. 43 before 0.144.0, 123 before 0.149.0.
    'Mathlib.CategoryTheory.Adjunction.Basic': (theorems: 130, definitions: 3),
    // 4 refused. 78 before 0.144.0, 146 before 0.147.0, 184 before 0.149.0,
    // 224 before 0.154.0, 228 before 0.155.0, 232 before 0.159.0.
    'Mathlib.CategoryTheory.Limits.Cones': (theorems: 264, definitions: 34),
  });
}
