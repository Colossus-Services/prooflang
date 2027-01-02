// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on chosen pullbacks, binary
/// products, equalizers in the opposite category, Kan extensions a functor
/// preserves, fibered categories and the center of a monoidal one, added in
/// 0.158.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.CategoryTheory.FiberedCategory.HomLift': (
      theorems: 43,
      definitions: 0,
    ),
    // 4 refused.
    'Mathlib.CategoryTheory.Functor.KanExtension.Preserves': (
      theorems: 56,
      definitions: 4,
    ),
    // 2 refused.
    'Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan': (
      theorems: 56,
      definitions: 8,
    ),
    // 8 refused.
    'Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers': (
      theorems: 20,
      definitions: 11,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback': (
      theorems: 62,
      definitions: 4,
    ),
    // None refused. 28 before 0.159.0.
    'Mathlib.CategoryTheory.Monoidal.Center': (theorems: 58, definitions: 2),
  });
}
