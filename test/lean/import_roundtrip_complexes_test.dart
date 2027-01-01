// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the homology of short
/// complexes, cofibers and total complexes, triangulated categories,
/// localizations and hypercovers, added in 0.152.0.
void main() {
  roundTripSuite(const {
    // 1 refused.
    'Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic': (
      theorems: 49,
      definitions: 3,
    ),
    // 2 refused. 73 before 0.154.0.
    'Mathlib.Algebra.Homology.HomotopyCofiber': (theorems: 88, definitions: 8),
    // 7 refused. 195 before 0.154.0, 208 before 0.155.0.
    'Mathlib.Algebra.Homology.ShortComplex.Homology': (
      theorems: 228,
      definitions: 26,
    ),
    // 2 refused. 48 before 0.154.0, without what `mapShortComplex` gives, 74
    // before 0.158.0.
    'Mathlib.Algebra.Homology.ShortComplex.PreservesHomology': (
      theorems: 103,
      definitions: 1,
    ),
    // 2 refused. 132 before 0.154.0, 136 before 0.155.0.
    'Mathlib.Algebra.Homology.ShortComplex.SnakeLemma': (
      theorems: 140,
      definitions: 3,
    ),
    // 8 refused. 36 before 0.154.0, 45 before 0.157.0.
    'Mathlib.Algebra.Homology.TotalComplex': (theorems: 54, definitions: 0),
    // 2 refused.
    'Mathlib.CategoryTheory.Limits.Shapes.Diagonal': (
      theorems: 62,
      definitions: 0,
    ),
    // 1 refused. 106 before 0.154.0.
    'Mathlib.CategoryTheory.Localization.CalculusOfFractions': (
      theorems: 110,
      definitions: 15,
    ),
    // 11 refused. 24 before 0.154.0, 33 before 0.155.0.
    'Mathlib.CategoryTheory.Sites.ConcreteSheafification': (
      theorems: 34,
      definitions: 8,
    ),
    // 34 refused. 93 before 0.154.0, 114 before 0.158.0. Some of those refused
    // (`PreOneHypercover.isoMk_aux`) read back only with every implicit argument
    // named, which takes millions of characters.
    'Mathlib.CategoryTheory.Sites.Hypercover.One': (
      theorems: 137,
      definitions: 6,
    ),
    'Mathlib.CategoryTheory.Sites.Sieves.Functoriality': (
      theorems: 65,
      definitions: 2,
    ),
    // 4 refused. 89 before 0.158.0.
    'Mathlib.CategoryTheory.Triangulated.Pretriangulated': (
      theorems: 90,
      definitions: 1,
    ),
  });
}
