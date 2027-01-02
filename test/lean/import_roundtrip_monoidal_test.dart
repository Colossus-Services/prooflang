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
    // 1 refused. 124 before 0.154.0.
    'Mathlib.Algebra.Homology.HomotopyCategory.HomComplex': (
      theorems: 126,
      definitions: 0,
    ),
    // 12 refused. 64 before 0.151.0, 78 before 0.157.0.
    'Mathlib.CategoryTheory.Monoidal.Cartesian.Grp': (
      theorems: 82,
      definitions: 4,
    ),
    // 16 refused. 140 before 0.151.0, 182 before 0.157.0, 214 before 0.160.0.
    'Mathlib.CategoryTheory.Monoidal.Grp': (theorems: 246, definitions: 16),
    // 14 refused. 36 before 0.151.0, 94 before 0.159.0.
    'Mathlib.CategoryTheory.Monoidal.Opposite': (theorems: 118, definitions: 1),
    'Mathlib.CategoryTheory.Monoidal.Rigid.Basic': (
      theorems: 44,
      definitions: 17,
    ),
    // 17 refused. 140 before 0.152.0, 142 before 0.154.0, 145 before 0.155.0,
    // 148 before 0.158.0, 150 before 0.159.0.
    'Mathlib.CategoryTheory.Sites.Hypercover.Zero': (
      theorems: 162,
      definitions: 13,
    ),
    // 7 refused. 70 before 0.152.0, 72 before 0.154.0.
    'Mathlib.CategoryTheory.Sites.IsSheafFor': (theorems: 73, definitions: 14),
  });
}
