// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on sieves and coverages,
/// shifts, actions of monoidal categories, Kan extensions, schemes and
/// simplicial sets, added in 0.151.0.
void main() {
  roundTripSuite(const {
    // 60 refused.
    'Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic': (
      theorems: 8,
      definitions: 4,
    ),
    // 60 refused.
    'Mathlib.Algebra.Category.ModuleCat.Presheaf': (
      theorems: 8,
      definitions: 1,
    ),
    // 38 refused.
    'Mathlib.AlgebraicGeometry.Morphisms.Basic': (theorems: 17, definitions: 1),
    // 62 refused.
    'Mathlib.AlgebraicGeometry.Scheme': (theorems: 124, definitions: 11),
    // 12 refused.
    'Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic': (
      theorems: 34,
      definitions: 3,
    ),
    // 4 refused.
    'Mathlib.AlgebraicTopology.SimplicialSet.Degenerate': (
      theorems: 28,
      definitions: 2,
    ),
    // 24 refused.
    'Mathlib.CategoryTheory.Functor.KanExtension.Pointwise': (
      theorems: 38,
      definitions: 6,
    ),
    // 54 refused.
    'Mathlib.CategoryTheory.Join.Basic': (theorems: 34, definitions: 1),
    'Mathlib.CategoryTheory.Limits.Preserves.Opposites': (
      theorems: 176,
      definitions: 0,
    ),
    // 17 refused.
    'Mathlib.CategoryTheory.Monoidal.Action.Basic': (
      theorems: 143,
      definitions: 1,
    ),
    // 4 refused.
    'Mathlib.CategoryTheory.Monoidal.End': (theorems: 64, definitions: 0),
    'Mathlib.CategoryTheory.Monoidal.Preadditive': (
      theorems: 56,
      definitions: 0,
    ),
    // 3 refused.
    'Mathlib.CategoryTheory.Shift.Basic': (theorems: 75, definitions: 7),
    'Mathlib.CategoryTheory.Shift.ShiftedHom': (theorems: 34, definitions: 3),
    // 1 refused.
    'Mathlib.CategoryTheory.Sites.Coverage': (theorems: 32, definitions: 2),
    // 9 refused.
    'Mathlib.CategoryTheory.Sites.DenseSubsite.Basic': (
      theorems: 73,
      definitions: 6,
    ),
    'Mathlib.CategoryTheory.Sites.Sieves.Basic': (theorems: 74, definitions: 2),
    // 3 refused.
    'Mathlib.CategoryTheory.Subobject.Limits': (theorems: 75, definitions: 7),
    'Mathlib.CategoryTheory.Triangulated.Subcategory': (
      theorems: 62,
      definitions: 3,
    ),
    // 21 refused.
    'Mathlib.Geometry.RingedSpace.LocallyRingedSpace': (
      theorems: 54,
      definitions: 3,
    ),
    'Mathlib.Topology.Category.TopCat.Limits.Pullbacks': (
      theorems: 33,
      definitions: 0,
    ),
  });
}
