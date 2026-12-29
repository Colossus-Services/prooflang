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
    // 17 refused.
    'Mathlib.Algebra.Homology.HomotopyCofiber': (theorems: 73, definitions: 6),
    // 43 refused.
    'Mathlib.Algebra.Homology.ShortComplex.Homology': (
      theorems: 195,
      definitions: 17,
    ),
    // 60 refused.
    'Mathlib.Algebra.Homology.ShortComplex.PreservesHomology': (
      theorems: 48,
      definitions: 0,
    ),
    // 10 refused.
    'Mathlib.Algebra.Homology.ShortComplex.SnakeLemma': (
      theorems: 132,
      definitions: 3,
    ),
    // 26 refused.
    'Mathlib.Algebra.Homology.TotalComplex': (theorems: 36, definitions: 0),
    // 2 refused.
    'Mathlib.CategoryTheory.Limits.Shapes.Diagonal': (
      theorems: 62,
      definitions: 0,
    ),
    // 5 refused.
    'Mathlib.CategoryTheory.Localization.CalculusOfFractions': (
      theorems: 106,
      definitions: 15,
    ),
    // 23 refused.
    'Mathlib.CategoryTheory.Sites.ConcreteSheafification': (
      theorems: 24,
      definitions: 7,
    ),
    // 80 refused. Some of them (`PreOneHypercover.isoMk_aux`) read back only
    // with every implicit argument named, which takes millions of characters.
    'Mathlib.CategoryTheory.Sites.Hypercover.One': (
      theorems: 93,
      definitions: 3,
    ),
    'Mathlib.CategoryTheory.Sites.Sieves.Functoriality': (
      theorems: 65,
      definitions: 2,
    ),
    // 5 refused.
    'Mathlib.CategoryTheory.Triangulated.Pretriangulated': (
      theorems: 89,
      definitions: 1,
    ),
  });
}
