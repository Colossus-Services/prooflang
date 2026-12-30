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
    // 49 refused. 171 before 0.149.0, 208 before 0.150.0, 236 before 0.152.0.
    'Mathlib.CategoryTheory.Comma.Over.Basic': (theorems: 244, definitions: 37),
    // 24 refused. 184 before 0.149.0, 256 before 0.150.0, 294 before 0.152.0.
    'Mathlib.CategoryTheory.Comma.StructuredArrow.Basic': (
      theorems: 296,
      definitions: 28,
    ),
    // 79 refused. 79 before 0.148.0, 81 before 0.150.0.
    'Mathlib.CategoryTheory.ComposableArrows.Basic': (
      theorems: 101,
      definitions: 7,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Filtered.Basic': (theorems: 77, definitions: 14),
    // 2 refused. 127 before 0.148.0.
    'Mathlib.CategoryTheory.Generator.Basic': (theorems: 129, definitions: 8),
    // 7 refused.
    'Mathlib.CategoryTheory.MorphismProperty.Limits': (
      theorems: 104,
      definitions: 3,
    ),
    // 1 refused. 105 before 0.148.0, 106 before 0.149.0.
    'Mathlib.CategoryTheory.Limits.Final': (theorems: 108, definitions: 16),
    // None refused. 96 before 0.148.0, 98 before 0.149.0, 108 before 0.153.0.
    'Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback': (
      theorems: 112,
      definitions: 14,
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
      definitions: 6,
    ),
    // 45 refused. 139 before 0.148.0, 146 before 0.150.0.
    'Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer': (
      theorems: 178,
      definitions: 30,
    ),
    // 16 refused. 77 before 0.150.0.
    'Mathlib.CategoryTheory.Preadditive.Biproducts': (
      theorems: 83,
      definitions: 0,
    ),
    // 20 refused. 234 before 0.149.0, 238 before 0.150.0.
    'Mathlib.CategoryTheory.Monoidal.Functor': (theorems: 240, definitions: 6),
    // 2 refused. 70 before 0.149.0.
    'Mathlib.CategoryTheory.Monoidal.Closed.Basic': (
      theorems: 72,
      definitions: 14,
    ),
    // 18 refused. 174 before 0.149.0, 176 before 0.150.0.
    'Mathlib.CategoryTheory.Monoidal.Cartesian.Basic': (
      theorems: 177,
      definitions: 5,
    ),
    // 52 refused. 219 before 0.149.0, 239 before 0.150.0.
    'Mathlib.CategoryTheory.Monoidal.Mon': (theorems: 295, definitions: 6),
  });
}
