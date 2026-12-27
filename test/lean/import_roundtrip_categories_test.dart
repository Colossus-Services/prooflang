// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the first modules on categories,
/// added in 0.143.0.
///
/// Most of what they refuse reads back with another meaning: Lean sees an
/// arrow `F ⟶ G` between functors as a natural transformation, and
/// `(F ⋙ G).obj X` as `G.obj (F.obj X)`, by unfolding a definition or an
/// instance that ProofLang's checker does not.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.CategoryTheory.Category.Basic': (theorems: 34, definitions: 2),
    'Mathlib.CategoryTheory.NatTrans': (theorems: 12, definitions: 0),
    'Mathlib.CategoryTheory.Iso': (theorems: 129, definitions: 3),
    'Mathlib.CategoryTheory.EpiMono': (theorems: 60, definitions: 2),
    // 6 refused.
    'Mathlib.CategoryTheory.Functor.Basic': (theorems: 12, definitions: 1),
    // 55 refused.
    'Mathlib.CategoryTheory.NatIso': (theorems: 7, definitions: 0),
    // 174 refused.
    'Mathlib.CategoryTheory.Equivalence': (theorems: 18, definitions: 1),
    // 89 refused.
    'Mathlib.CategoryTheory.Opposites': (theorems: 107, definitions: 3),
    // 74 refused.
    'Mathlib.CategoryTheory.Products.Basic': (theorems: 33, definitions: 2),
    // 119 refused.
    'Mathlib.CategoryTheory.Yoneda': (theorems: 50, definitions: 19),
    // 100 refused.
    'Mathlib.CategoryTheory.Adjunction.Basic': (theorems: 43, definitions: 2),
    // 283 refused.
    'Mathlib.CategoryTheory.Limits.Cones': (theorems: 78, definitions: 8),
  });
}
