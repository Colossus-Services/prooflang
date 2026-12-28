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
    // None refused. 12 before 0.148.0.
    'Mathlib.CategoryTheory.Functor.Const': (theorems: 14, definitions: 0),
    // 55 refused. 75 before 0.148.0.
    'Mathlib.CategoryTheory.Whiskering': (theorems: 86, definitions: 7),
    // 18 refused. 122 before 0.145.0, 153 before 0.148.0.
    'Mathlib.CategoryTheory.Comma.Basic': (theorems: 158, definitions: 7),
    // 9 refused. 24 before 0.146.0, with `Arrow.left` and `right` each under
    // two names; 62 before 0.147.0.
    'Mathlib.CategoryTheory.Comma.Arrow': (theorems: 82, definitions: 9),
    // 4 refused. 57 before 0.148.0.
    'Mathlib.CategoryTheory.Types.Basic': (theorems: 63, definitions: 5),
    'Mathlib.CategoryTheory.Groupoid': (theorems: 23, definitions: 1),
    'Mathlib.CategoryTheory.Limits.IsLimit': (theorems: 100, definitions: 16),
    // 4 refused. 97 before 0.146.0, with `limit` and `colimit` as `Arrow`'s;
    // 160 before 0.147.0.
    'Mathlib.CategoryTheory.Limits.HasLimits': (theorems: 180, definitions: 27),
    // 43 refused.
    'Mathlib.CategoryTheory.Limits.Shapes.Products': (
      theorems: 141,
      definitions: 8,
    ),
    // 56 refused. 105 before 0.145.0, without the arrows of the shape.
    'Mathlib.CategoryTheory.Limits.Shapes.Equalizers': (
      theorems: 126,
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
      definitions: 5,
    ),
    'Mathlib.CategoryTheory.Preadditive.AdditiveFunctor': (
      theorems: 38,
      definitions: 5,
    ),
  });
}
