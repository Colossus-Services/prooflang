// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on partial adjoints, Kan
/// extensions and lifts in a bicategory, chosen pullbacks, objects with an
/// action, coverings of quivers, and quasi-finite and quasi-separated morphisms,
/// added in 0.160.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite': (
      theorems: 24,
      definitions: 1,
    ),
    // 16 refused.
    'Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated': (
      theorems: 19,
      definitions: 0,
    ),
    // 23 refused.
    'Mathlib.CategoryTheory.Action.Monoidal': (theorems: 16, definitions: 0),
    // None refused. 26 before 0.162.0.
    'Mathlib.CategoryTheory.Adjunction.PartialAdjoint': (
      theorems: 30,
      definitions: 6,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Bicategory.Kan.HasKan': (
      theorems: 36,
      definitions: 18,
    ),
    // 21 refused. 40 before 0.162.0.
    'Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong': (
      theorems: 45,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Monoidal.Limits.Shapes.Pullback': (
      theorems: 44,
      definitions: 0,
    ),
    // 4 refused.
    'Mathlib.CategoryTheory.ObjectProperty.Opposite': (
      theorems: 22,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck': (
      theorems: 22,
      definitions: 2,
    ),
    // 4 refused.
    'Mathlib.Combinatorics.Quiver.Covering': (theorems: 28, definitions: 3),
  });
}
