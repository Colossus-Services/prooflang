// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on functor categories,
/// comma categories, limits, monoidal and preadditive categories, added in
/// 0.144.0. The first ones on categories are in
/// `import_roundtrip_categories_test.dart`.
void main() {
  roundTripSuite(const {
    'Mathlib.CategoryTheory.Functor.Category': (theorems: 43, definitions: 0),
    'Mathlib.CategoryTheory.Functor.FullyFaithful': (
      theorems: 52,
      definitions: 1,
    ),
    'Mathlib.CategoryTheory.Functor.Const': (theorems: 10, definitions: 0),
    'Mathlib.CategoryTheory.Whiskering': (theorems: 74, definitions: 6),
    'Mathlib.CategoryTheory.Comma.Basic': (theorems: 122, definitions: 5),
    'Mathlib.CategoryTheory.Comma.Arrow': (theorems: 24, definitions: 5),
    'Mathlib.CategoryTheory.Types.Basic': (theorems: 56, definitions: 5),
    'Mathlib.CategoryTheory.Groupoid': (theorems: 19, definitions: 1),
    'Mathlib.CategoryTheory.Limits.IsLimit': (theorems: 100, definitions: 14),
    'Mathlib.CategoryTheory.Limits.HasLimits': (theorems: 97, definitions: 7),
    'Mathlib.CategoryTheory.Limits.Shapes.Products': (
      theorems: 135,
      definitions: 6,
    ),
    'Mathlib.CategoryTheory.Limits.Shapes.Equalizers': (
      theorems: 105,
      definitions: 6,
    ),
    'Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms': (
      theorems: 102,
      definitions: 8,
    ),
    'Mathlib.CategoryTheory.Preadditive.Basic': (theorems: 60, definitions: 0),
    'Mathlib.CategoryTheory.Monoidal.Category': (theorems: 220, definitions: 1),
    'Mathlib.CategoryTheory.Adjunction.Unique': (theorems: 30, definitions: 2),
  });
}
