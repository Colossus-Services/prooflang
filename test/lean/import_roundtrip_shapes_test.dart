// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules of `CategoryTheory` on
/// limits of a given shape (pullbacks, kernels, multiequalizers, biproducts),
/// objects over another, filtered categories, and monoidal categories, their
/// functors and their monoid objects, added in 0.147.0. The earlier ones are
/// in `import_roundtrip_categories_test.dart` and
/// `import_roundtrip_limits_test.dart`.
///
/// Most of what is refused reads back with an implicit argument in another
/// form than Lean keeps it in, or needs a functor unfolded further than the
/// checker does.
void main() {
  roundTripSuite(const {
    // 133 refused. 171 before 0.149.0.
    'Mathlib.CategoryTheory.Comma.Over.Basic': (theorems: 208, definitions: 32),
    // 105 refused. 184 before 0.149.0.
    'Mathlib.CategoryTheory.Comma.StructuredArrow.Basic': (
      theorems: 256,
      definitions: 26,
    ),
    // 103 refused. 79 before 0.148.0.
    'Mathlib.CategoryTheory.ComposableArrows.Basic': (
      theorems: 81,
      definitions: 7,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Filtered.Basic': (theorems: 77, definitions: 14),
    // 4 refused. 127 before 0.148.0.
    'Mathlib.CategoryTheory.Generator.Basic': (theorems: 129, definitions: 8),
    // 7 refused.
    'Mathlib.CategoryTheory.MorphismProperty.Limits': (
      theorems: 104,
      definitions: 3,
    ),
    // 1 refused. 105 before 0.148.0, 106 before 0.149.0.
    'Mathlib.CategoryTheory.Limits.Final': (theorems: 108, definitions: 16),
    // 4 refused. 96 before 0.148.0, 98 before 0.149.0.
    'Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback': (
      theorems: 108,
      definitions: 2,
    ),
    // 4 refused.
    'Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs': (
      theorems: 70,
      definitions: 2,
    ),
    // 4 refused.
    'Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic': (
      theorems: 90,
      definitions: 0,
    ),
    // 8 refused. 119 before 0.148.0, 129 before 0.149.0.
    'Mathlib.CategoryTheory.Limits.Shapes.Kernels': (
      theorems: 133,
      definitions: 4,
    ),
    // 78 refused. 139 before 0.148.0.
    'Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer': (
      theorems: 146,
      definitions: 22,
    ),
    // 22 refused.
    'Mathlib.CategoryTheory.Preadditive.Biproducts': (
      theorems: 77,
      definitions: 0,
    ),
    // 22 refused. 234 before 0.149.0.
    'Mathlib.CategoryTheory.Monoidal.Functor': (theorems: 238, definitions: 6),
    // 2 refused. 70 before 0.149.0.
    'Mathlib.CategoryTheory.Monoidal.Closed.Basic': (
      theorems: 72,
      definitions: 14,
    ),
    // 27 refused. 174 before 0.149.0.
    'Mathlib.CategoryTheory.Monoidal.Cartesian.Basic': (
      theorems: 176,
      definitions: 3,
    ),
    // 108 refused. 219 before 0.149.0.
    'Mathlib.CategoryTheory.Monoidal.Mon': (theorems: 239, definitions: 6),
  });
}
