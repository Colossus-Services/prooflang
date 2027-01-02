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
    // 14 refused. 171 before 0.149.0, 208 before 0.150.0, 236 before 0.152.0,
    // 244 before 0.154.0, 264 before 0.158.0, 270 before 0.159.0.
    'Mathlib.CategoryTheory.Comma.Over.Basic': (theorems: 274, definitions: 37),
    // 16 refused. 184 before 0.149.0, 256 before 0.150.0, 294 before 0.152.0,
    // 296 before 0.155.0, 298 before 0.159.0.
    'Mathlib.CategoryTheory.Comma.StructuredArrow.Basic': (
      theorems: 302,
      definitions: 28,
    ),
    // 77 refused. 79 before 0.148.0, 81 before 0.150.0, 101 before 0.155.0, 102
    // before 0.158.0.
    'Mathlib.CategoryTheory.ComposableArrows.Basic': (
      theorems: 103,
      definitions: 7,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Filtered.Basic': (theorems: 77, definitions: 14),
    // None refused. 127 before 0.148.0, 129 before 0.162.0.
    'Mathlib.CategoryTheory.Generator.Basic': (theorems: 131, definitions: 8),
    // 3 refused. 104 before 0.162.0.
    'Mathlib.CategoryTheory.MorphismProperty.Limits': (
      theorems: 108,
      definitions: 3,
    ),
    // 1 refused. 105 before 0.148.0, 106 before 0.149.0.
    'Mathlib.CategoryTheory.Limits.Final': (theorems: 108, definitions: 16),
    // None refused. 96 before 0.148.0, 98 before 0.149.0, 108 before 0.153.0.
    'Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback': (
      theorems: 112,
      definitions: 17,
    ),
    // None refused. 70 before 0.154.0.
    'Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs': (
      theorems: 74,
      definitions: 8,
    ),
    // None refused. 90 before 0.158.0.
    'Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic': (
      theorems: 94,
      definitions: 0,
    ),
    // None refused. 119 before 0.148.0, 129 before 0.149.0, 133 before 0.154.0,
    // 137 before 0.158.0.
    'Mathlib.CategoryTheory.Limits.Shapes.Kernels': (
      theorems: 141,
      definitions: 8,
    ),
    // 9 refused. 139 before 0.148.0, 146 before 0.150.0, 178 before 0.154.0.
    'Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer': (
      theorems: 205,
      definitions: 30,
    ),
    // 8 refused. 77 before 0.150.0, 83 before 0.154.0.
    'Mathlib.CategoryTheory.Preadditive.Biproducts': (
      theorems: 91,
      definitions: 0,
    ),
    // 4 refused. 234 before 0.149.0, 238 before 0.150.0, 240 before 0.157.0.
    'Mathlib.CategoryTheory.Monoidal.Functor': (theorems: 256, definitions: 6),
    // 2 refused. 70 before 0.149.0.
    'Mathlib.CategoryTheory.Monoidal.Closed.Basic': (
      theorems: 72,
      definitions: 14,
    ),
    // 13 refused. 174 before 0.149.0, 176 before 0.150.0, 177 before 0.157.0,
    // 181 before 0.159.0.
    'Mathlib.CategoryTheory.Monoidal.Cartesian.Basic': (
      theorems: 182,
      definitions: 7,
    ),
    // 12 refused. 219 before 0.149.0, 239 before 0.150.0, 295 before 0.157.0.
    'Mathlib.CategoryTheory.Monoidal.Mon': (theorems: 335, definitions: 6),
  });
}
