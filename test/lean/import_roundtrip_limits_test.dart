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
    // None refused. 52 before 0.152.0.
    'Mathlib.CategoryTheory.Functor.FullyFaithful': (
      theorems: 54,
      definitions: 1,
    ),
    // None refused. 12 before 0.148.0.
    'Mathlib.CategoryTheory.Functor.Const': (theorems: 14, definitions: 0),
    // None refused. 75 before 0.148.0, 86 before 0.149.0, 121 before 0.150.0.
    'Mathlib.CategoryTheory.Whiskering': (theorems: 141, definitions: 11),
    // 9 refused. 122 before 0.145.0, 153 before 0.148.0, 158 before 0.149.0.
    'Mathlib.CategoryTheory.Comma.Basic': (theorems: 165, definitions: 9),
    // 1 refused. 24 before 0.146.0, with `Arrow.left` and `right` each under
    // two names; 62 before 0.147.0, 82 before 0.149.0, 85 before 0.150.0, 86
    // before 0.152.0.
    'Mathlib.CategoryTheory.Comma.Arrow': (theorems: 88, definitions: 11),
    // 4 refused. 57 before 0.148.0.
    'Mathlib.CategoryTheory.Types.Basic': (theorems: 63, definitions: 6),
    'Mathlib.CategoryTheory.Groupoid': (theorems: 23, definitions: 1),
    // 2 refused. 100 before 0.149.0.
    'Mathlib.CategoryTheory.Limits.IsLimit': (theorems: 108, definitions: 26),
    // None refused. 97 before 0.146.0, with `limit` and `colimit` as `Arrow`'s;
    // 160 before 0.147.0, 180 before 0.149.0.
    'Mathlib.CategoryTheory.Limits.HasLimits': (theorems: 184, definitions: 31),
    // 4 refused. 141 before 0.149.0, 145 before 0.150.0, 159 before 0.152.0, 163
    // before 0.157.0.
    'Mathlib.CategoryTheory.Limits.Shapes.Products': (
      theorems: 175,
      definitions: 18,
    ),
    // 6 refused. 105 before 0.145.0, without the arrows of the shape; 126
    // before 0.150.0, without what the diagram gives at each object; 166 before
    // 0.154.0, without what a fork made of an arrow is.
    'Mathlib.CategoryTheory.Limits.Shapes.Equalizers': (
      theorems: 176,
      definitions: 12,
    ),
    // None refused. 102 before 0.151.0, 103 before 0.154.0.
    'Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms': (
      theorems: 105,
      definitions: 9,
    ),
    // 6 refused. 66 before 0.151.0.
    'Mathlib.CategoryTheory.Preadditive.Basic': (theorems: 68, definitions: 0),
    // None refused. 222 before 0.149.0, 226 before 0.157.0.
    'Mathlib.CategoryTheory.Monoidal.Category': (theorems: 232, definitions: 1),
    'Mathlib.CategoryTheory.Adjunction.Unique': (theorems: 30, definitions: 2),
    // Added in 0.145.0, as the next two. None refused. 63 before 0.149.0, 66
    // before 0.152.0.
    'Mathlib.CategoryTheory.Limits.FunctorCategory.Basic': (
      theorems: 86,
      definitions: 2,
    ),
    // None refused. 104 before 0.151.0, 130 before 0.155.0, 133 before 0.157.0.
    'Mathlib.CategoryTheory.Monoidal.Braided.Basic': (
      theorems: 137,
      definitions: 6,
    ),
    // 1 refused. 38 before 0.151.0.
    'Mathlib.CategoryTheory.Preadditive.AdditiveFunctor': (
      theorems: 41,
      definitions: 6,
    ),
  });
}
