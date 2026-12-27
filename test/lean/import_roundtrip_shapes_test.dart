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
    // 186 refused.
    'Mathlib.CategoryTheory.Comma.Over.Basic': (theorems: 171, definitions: 30),
    // 184 refused.
    'Mathlib.CategoryTheory.Comma.StructuredArrow.Basic': (
      theorems: 184,
      definitions: 26,
    ),
    // 105 refused.
    'Mathlib.CategoryTheory.ComposableArrows.Basic': (
      theorems: 79,
      definitions: 7,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Filtered.Basic': (theorems: 77, definitions: 14),
    // 6 refused.
    'Mathlib.CategoryTheory.Generator.Basic': (theorems: 127, definitions: 8),
    // 7 refused.
    'Mathlib.CategoryTheory.MorphismProperty.Limits': (
      theorems: 104,
      definitions: 3,
    ),
    // 8 refused.
    'Mathlib.CategoryTheory.Limits.Final': (theorems: 105, definitions: 13),
    // 16 refused.
    'Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback': (
      theorems: 96,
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
    // 36 refused.
    'Mathlib.CategoryTheory.Limits.Shapes.Kernels': (
      theorems: 119,
      definitions: 4,
    ),
    // 87 refused.
    'Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer': (
      theorems: 139,
      definitions: 20,
    ),
    // 28 refused.
    'Mathlib.CategoryTheory.Preadditive.Biproducts': (
      theorems: 77,
      definitions: 0,
    ),
    // 26 refused.
    'Mathlib.CategoryTheory.Monoidal.Functor': (theorems: 234, definitions: 4),
    // 4 refused.
    'Mathlib.CategoryTheory.Monoidal.Closed.Basic': (
      theorems: 70,
      definitions: 14,
    ),
    // 29 refused.
    'Mathlib.CategoryTheory.Monoidal.Cartesian.Basic': (
      theorems: 174,
      definitions: 3,
    ),
    // 128 refused.
    'Mathlib.CategoryTheory.Monoidal.Mon': (theorems: 219, definitions: 6),
  });
}
