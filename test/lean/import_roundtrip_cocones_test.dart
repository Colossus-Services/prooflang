// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on complexes extended,
/// opposite and of one object, mapping cocones, t-structures, localizations,
/// Reedy categories and quasicategories, added in 0.160.0.
void main() {
  roundTripSuite(const {
    // 13 refused.
    'Mathlib.Algebra.Homology.Embedding.ExtendHomology': (
      theorems: 39,
      definitions: 2,
    ),
    // 2 refused.
    'Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone': (
      theorems: 40,
      definitions: 0,
    ),
    // 2 refused.
    'Mathlib.Algebra.Homology.Opposite': (theorems: 56, definitions: 0),
    // 2 refused.
    'Mathlib.Algebra.Homology.Single': (theorems: 28, definitions: 1),
    // None refused.
    'Mathlib.Algebra.Homology.SingleHomology': (theorems: 40, definitions: 1),
    // None refused.
    'Mathlib.AlgebraicTopology.Quasicategory.TwoTruncated': (
      theorems: 28,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.AlgebraicTopology.Reedy.Basic': (theorems: 29, definitions: 2),
    // None refused.
    'Mathlib.CategoryTheory.Localization.Bousfield': (
      theorems: 24,
      definitions: 4,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Localization.SmallShiftedHom': (
      theorems: 26,
      definitions: 3,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Triangulated.TStructure.Basic': (
      theorems: 35,
      definitions: 3,
    ),
  });
}
