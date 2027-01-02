// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on gluings and stalks of
/// schemes, skeletons and horns of simplicial sets, resolutions, algebras of an
/// endofunctor, small object arguments, shifts and triangulated opposites, added
/// in 0.157.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.Homology.Embedding.AreComplementary': (
      theorems: 30,
      definitions: 5,
    ),
    // 14 refused. 25 before 0.158.0.
    'Mathlib.AlgebraicGeometry.Gluing': (theorems: 39, definitions: 1),
    // None refused. 32 before 0.158.0, 33 before 0.159.0, 34 before 0.162.0.
    'Mathlib.AlgebraicGeometry.Stalk': (theorems: 42, definitions: 2),
    // 12 refused.
    'Mathlib.AlgebraicTopology.SimplicialSet.HornColimits': (
      theorems: 32,
      definitions: 1,
    ),
    // 18 refused.
    'Mathlib.AlgebraicTopology.SimplicialSet.Skeleton': (
      theorems: 39,
      definitions: 0,
    ),
    'Mathlib.CategoryTheory.Abelian.NonPreadditive': (
      theorems: 42,
      definitions: 0,
    ),
    // 16 refused. 74 before 0.158.0.
    'Mathlib.CategoryTheory.Endofunctor.Algebra': (
      theorems: 90,
      definitions: 2,
    ),
    // 7 refused.
    'Mathlib.CategoryTheory.Localization.Resolution': (
      theorems: 69,
      definitions: 2,
    ),
    'Mathlib.CategoryTheory.Shift.Adjunction': (theorems: 40, definitions: 0),
    // None refused. 68 before 0.158.0.
    'Mathlib.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense': (
      theorems: 75,
      definitions: 5,
    ),
    // 11 refused. 34 before 0.158.0.
    'Mathlib.CategoryTheory.SmallObject.IsCardinalForSmallObjectArgument': (
      theorems: 37,
      definitions: 0,
    ),
    // 5 refused.
    'Mathlib.CategoryTheory.SmallObject.Iteration.Basic': (
      theorems: 49,
      definitions: 5,
    ),
    // 2 refused.
    'Mathlib.CategoryTheory.Triangulated.Opposite.Basic': (
      theorems: 41,
      definitions: 1,
    ),
  });
}
