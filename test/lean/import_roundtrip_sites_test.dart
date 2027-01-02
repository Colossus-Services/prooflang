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
    // 1 refused. 8 before 0.152.0, without the elements of a tensor product.
    'Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic': (
      theorems: 67,
      definitions: 7,
    ),
    // 26 refused. 8 before 0.152.0.
    'Mathlib.Algebra.Category.ModuleCat.Presheaf': (
      theorems: 35,
      definitions: 1,
    ),
    // 6 refused. 17 before 0.152.0, 35 before 0.154.0, 37 before 0.158.0, 38
    // before 0.162.0.
    'Mathlib.AlgebraicGeometry.Morphisms.Basic': (theorems: 46, definitions: 4),
    // 9 refused. 124 before 0.154.0, 142 before 0.155.0, 158 before 0.158.0, 171
    // before 0.162.0.
    'Mathlib.AlgebraicGeometry.Scheme': (theorems: 172, definitions: 15),
    // 7 refused. 34 before 0.158.0.
    'Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic': (
      theorems: 39,
      definitions: 3,
    ),
    // 2 refused. 28 before 0.162.0.
    'Mathlib.AlgebraicTopology.SimplicialSet.Degenerate': (
      theorems: 30,
      definitions: 2,
    ),
    // None refused. 38 before 0.154.0, 42 before 0.158.0.
    'Mathlib.CategoryTheory.Functor.KanExtension.Pointwise': (
      theorems: 60,
      definitions: 12,
    ),
    // 16 refused. 34 before 0.154.0, 40 before 0.158.0, 56 before 0.161.0.
    'Mathlib.CategoryTheory.Join.Basic': (theorems: 60, definitions: 1),
    'Mathlib.CategoryTheory.Limits.Preserves.Opposites': (
      theorems: 176,
      definitions: 0,
    ),
    // None refused. 143 before 0.157.0.
    'Mathlib.CategoryTheory.Monoidal.Action.Basic': (
      theorems: 160,
      definitions: 1,
    ),
    // 4 refused.
    'Mathlib.CategoryTheory.Monoidal.End': (theorems: 64, definitions: 0),
    'Mathlib.CategoryTheory.Monoidal.Preadditive': (
      theorems: 56,
      definitions: 0,
    ),
    // 3 refused.
    'Mathlib.CategoryTheory.Shift.Basic': (theorems: 75, definitions: 6),
    'Mathlib.CategoryTheory.Shift.ShiftedHom': (theorems: 34, definitions: 3),
    // 1 refused.
    'Mathlib.CategoryTheory.Sites.Coverage': (theorems: 32, definitions: 2),
    // 3 refused. 73 before 0.154.0.
    'Mathlib.CategoryTheory.Sites.DenseSubsite.Basic': (
      theorems: 77,
      definitions: 9,
    ),
    'Mathlib.CategoryTheory.Sites.Sieves.Basic': (theorems: 74, definitions: 2),
    // None refused. 75 before 0.152.0.
    'Mathlib.CategoryTheory.Subobject.Limits': (theorems: 77, definitions: 7),
    'Mathlib.CategoryTheory.Triangulated.Subcategory': (
      theorems: 62,
      definitions: 3,
    ),
    // 7 refused. 54 before 0.155.0, 57 before 0.158.0.
    'Mathlib.Geometry.RingedSpace.LocallyRingedSpace': (
      theorems: 67,
      definitions: 5,
    ),
    'Mathlib.Topology.Category.TopCat.Limits.Pullbacks': (
      theorems: 33,
      definitions: 0,
    ),
  });
}
