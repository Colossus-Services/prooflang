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
    // 3 refused. 37 before 0.154.0.
    'Mathlib.Algebra.Homology.ExactSequence': (theorems: 44, definitions: 1),
    // 6 refused. 122 before 0.152.0, 127 before 0.157.0, 130 before 0.158.0.
    'Mathlib.Algebra.Homology.HomologicalComplex': (
      theorems: 134,
      definitions: 3,
    ),
    // None refused. 125 before 0.154.0.
    'Mathlib.Algebra.Homology.ShortComplex.Exact': (
      theorems: 144,
      definitions: 4,
    ),
    // 4 refused. 37 before 0.157.0.
    'Mathlib.AlgebraicTopology.SimplicialSet.Monoidal': (
      theorems: 56,
      definitions: 3,
    ),
    // 6 refused. 55 before 0.154.0.
    'Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex': (
      theorems: 57,
      definitions: 7,
    ),
    'Mathlib.CategoryTheory.Bicategory.Basic': (theorems: 141, definitions: 0),
    // None refused. 60 before 0.151.0.
    'Mathlib.CategoryTheory.EqToHom': (theorems: 62, definitions: 0),
    'Mathlib.CategoryTheory.IsConnected': (theorems: 60, definitions: 1),
    'Mathlib.CategoryTheory.Limits.Opposites': (theorems: 100, definitions: 20),
    // 16 refused. 144 before 0.150.0, 173 before 0.154.0.
    'Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts': (
      theorems: 181,
      definitions: 27,
    ),
    // 1 refused. 33 before 0.150.0, 35 before 0.154.0.
    'Mathlib.CategoryTheory.Limits.Types.Coproducts': (
      theorems: 38,
      definitions: 4,
    ),
    // None refused. 39 before 0.150.0.
    'Mathlib.CategoryTheory.Localization.Predicate': (
      theorems: 48,
      definitions: 16,
    ),
    // 7 refused. 88 before 0.150.0.
    'Mathlib.CategoryTheory.MorphismProperty.Basic': (
      theorems: 109,
      definitions: 14,
    ),
    // 12 refused. 86 before 0.150.0, 138 before 0.154.0, 139 before 0.160.0.
    'Mathlib.CategoryTheory.MorphismProperty.Comma': (
      theorems: 167,
      definitions: 19,
    ),
    // 3 refused. 36 before 0.150.0, 40 before 0.162.0.
    'Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape': (
      theorems: 42,
      definitions: 2,
    ),
    // None refused. 40 before 0.162.0.
    'Mathlib.CategoryTheory.Presentable.Basic': (theorems: 41, definitions: 0),
    // 1 refused.
    'Mathlib.CategoryTheory.ShrinkYoneda': (theorems: 66, definitions: 0),
    // 11 refused. 31 before 0.151.0.
    'Mathlib.CategoryTheory.Sites.Sheaf': (theorems: 37, definitions: 10),
    // 3 refused. 95 before 0.151.0, 96 before 0.152.0, 97 before 0.158.0, 98
    // before 0.162.0.
    'Mathlib.CategoryTheory.Subobject.Basic': (theorems: 99, definitions: 19),
    // 11 refused. 60 before 0.150.0, 61 before 0.155.0.
    'Mathlib.CategoryTheory.Subobject.Lattice': (theorems: 62, definitions: 7),
    // 14 refused. 26 before 0.151.0, 34 before 0.154.0, 48 before 0.158.0.
    'Mathlib.Topology.Sheaves.Stalks': (theorems: 57, definitions: 3),
  });
}
