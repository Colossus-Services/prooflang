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
    'Mathlib.CategoryTheory.Functor.Const': (theorems: 12, definitions: 0),
    'Mathlib.CategoryTheory.Whiskering': (theorems: 75, definitions: 6),
    // 26 refused. 122 before 0.145.0.
    'Mathlib.CategoryTheory.Comma.Basic': (theorems: 150, definitions: 5),
    // 29 refused. 24 before 0.146.0, with `Arrow.left` and `right` each under
    // two names.
    'Mathlib.CategoryTheory.Comma.Arrow': (theorems: 62, definitions: 4),
    'Mathlib.CategoryTheory.Types.Basic': (theorems: 57, definitions: 5),
    'Mathlib.CategoryTheory.Groupoid': (theorems: 23, definitions: 1),
    'Mathlib.CategoryTheory.Limits.IsLimit': (theorems: 100, definitions: 16),
    // 26 refused. 97 before 0.146.0, with `limit` and `colimit` as `Arrow`'s.
    'Mathlib.CategoryTheory.Limits.HasLimits': (theorems: 160, definitions: 9),
    'Mathlib.CategoryTheory.Limits.Shapes.Products': (
      theorems: 135,
      definitions: 6,
    ),
    // 64 refused. 105 before 0.145.0, without the arrows of the shape.
    'Mathlib.CategoryTheory.Limits.Shapes.Equalizers': (
      theorems: 118,
      definitions: 6,
    ),
    'Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms': (
      theorems: 102,
      definitions: 8,
    ),
    'Mathlib.CategoryTheory.Preadditive.Basic': (theorems: 66, definitions: 0),
    'Mathlib.CategoryTheory.Monoidal.Category': (theorems: 222, definitions: 1),
    'Mathlib.CategoryTheory.Adjunction.Unique': (theorems: 30, definitions: 2),
    // Added in 0.145.0: 23, 34 and 4 refused.
    'Mathlib.CategoryTheory.Limits.FunctorCategory.Basic': (
      theorems: 63,
      definitions: 2,
    ),
    'Mathlib.CategoryTheory.Monoidal.Braided.Basic': (
      theorems: 104,
      definitions: 4,
    ),
    'Mathlib.CategoryTheory.Preadditive.AdditiveFunctor': (
      theorems: 38,
      definitions: 5,
    ),
  });
}
