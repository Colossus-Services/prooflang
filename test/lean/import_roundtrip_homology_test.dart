// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on exact sequences,
/// homological complexes, subcomplexes of simplicial sets, sheaves, subobjects
/// and more of category theory, added in 0.149.0.
void main() {
  roundTripSuite(const {
    // 4 refused.
    'Mathlib.Algebra.Homology.Embedding.CochainComplex': (
      theorems: 39,
      definitions: 0,
    ),
    // 10 refused.
    'Mathlib.Algebra.Homology.ExactSequence': (theorems: 37, definitions: 1),
    // 19 refused.
    'Mathlib.Algebra.Homology.HomologicalComplex': (
      theorems: 122,
      definitions: 1,
    ),
    // 19 refused.
    'Mathlib.Algebra.Homology.ShortComplex.Exact': (
      theorems: 125,
      definitions: 2,
    ),
    // 23 refused.
    'Mathlib.AlgebraicTopology.SimplicialSet.Monoidal': (
      theorems: 37,
      definitions: 3,
    ),
    // 9 refused.
    'Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex': (
      theorems: 55,
      definitions: 6,
    ),
    'Mathlib.CategoryTheory.Bicategory.Basic': (theorems: 141, definitions: 0),
    // 2 refused.
    'Mathlib.CategoryTheory.EqToHom': (theorems: 60, definitions: 0),
    'Mathlib.CategoryTheory.IsConnected': (theorems: 60, definitions: 1),
    'Mathlib.CategoryTheory.Limits.Opposites': (theorems: 100, definitions: 8),
    // 58 refused.
    'Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts': (
      theorems: 144,
      definitions: 22,
    ),
    // 7 refused.
    'Mathlib.CategoryTheory.Limits.Types.Coproducts': (
      theorems: 33,
      definitions: 3,
    ),
    // 12 refused.
    'Mathlib.CategoryTheory.Localization.Predicate': (
      theorems: 39,
      definitions: 14,
    ),
    // 28 refused.
    'Mathlib.CategoryTheory.MorphismProperty.Basic': (
      theorems: 88,
      definitions: 14,
    ),
    // 119 refused.
    'Mathlib.CategoryTheory.MorphismProperty.Comma': (
      theorems: 86,
      definitions: 9,
    ),
    // 12 refused.
    'Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape': (
      theorems: 36,
      definitions: 1,
    ),
    // 1 refused.
    'Mathlib.CategoryTheory.Presentable.Basic': (theorems: 40, definitions: 0),
    // 1 refused.
    'Mathlib.CategoryTheory.ShrinkYoneda': (theorems: 66, definitions: 0),
    // 23 refused.
    'Mathlib.CategoryTheory.Sites.Sheaf': (theorems: 31, definitions: 8),
    // 9 refused.
    'Mathlib.CategoryTheory.Subobject.Basic': (theorems: 95, definitions: 19),
    // 14 refused.
    'Mathlib.CategoryTheory.Subobject.Lattice': (theorems: 60, definitions: 7),
    // 45 refused.
    'Mathlib.Topology.Sheaves.Stalks': (theorems: 26, definitions: 2),
  });
}
