// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on group objects, rigid
/// and opposite monoidal categories, sheaves and hypercovers, and the
/// homotopy category, added in 0.150.0.
void main() {
  roundTripSuite(const {
    // 3 refused.
    'Mathlib.Algebra.Category.Grp.EpiMono': (theorems: 56, definitions: 0),
    // 7 refused.
    'Mathlib.Algebra.Homology.HomotopyCategory.HomComplex': (
      theorems: 124,
      definitions: 0,
    ),
    // 32 refused.
    'Mathlib.CategoryTheory.Monoidal.Cartesian.Grp': (
      theorems: 64,
      definitions: 4,
    ),
    // 126 refused.
    'Mathlib.CategoryTheory.Monoidal.Grp': (theorems: 140, definitions: 8),
    // 96 refused.
    'Mathlib.CategoryTheory.Monoidal.Opposite': (theorems: 36, definitions: 1),
    'Mathlib.CategoryTheory.Monoidal.Rigid.Basic': (
      theorems: 44,
      definitions: 15,
    ),
    // 40 refused.
    'Mathlib.CategoryTheory.Sites.Hypercover.Zero': (
      theorems: 140,
      definitions: 11,
    ),
    // 11 refused.
    'Mathlib.CategoryTheory.Sites.IsSheafFor': (theorems: 70, definitions: 13),
  });
}
