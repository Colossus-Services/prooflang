// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on Kan extensions, reflexive
/// and wide coequalizers, van Kampen colimits, Grothendieck topologies,
/// truncations, anodyne extensions, limits and closed subschemes of schemes, and
/// group cohomology, added in 0.155.0.
void main() {
  roundTripSuite(const {
    // 16 refused. 35 before 0.158.0.
    'Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme': (
      theorems: 37,
      definitions: 1,
    ),
    // 8 refused. 41 before 0.158.0.
    'Mathlib.AlgebraicGeometry.Limits': (theorems: 44, definitions: 0),
    // 12 refused. 25 before 0.158.0.
    'Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme': (
      theorems: 29,
      definitions: 0,
    ),
    // 4 refused.
    'Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex':
        (theorems: 49, definitions: 1),
    // 23 refused. 27 before 0.157.0.
    'Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd': (
      theorems: 33,
      definitions: 3,
    ),
    // 6 refused.
    'Mathlib.AlgebraicTopology.SimplicialSet.Path': (
      theorems: 46,
      definitions: 2,
    ),
    'Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal': (
      theorems: 57,
      definitions: 4,
    ),
    'Mathlib.CategoryTheory.Bicategory.Adjunction.Mate': (
      theorems: 48,
      definitions: 12,
    ),
    // 5 refused. 26 before 0.158.0.
    'Mathlib.CategoryTheory.Category.ReflQuiv': (theorems: 42, definitions: 6),
    // 1 refused.
    'Mathlib.CategoryTheory.Comma.Presheaf.Basic': (
      theorems: 66,
      definitions: 12,
    ),
    'Mathlib.CategoryTheory.Functor.KanExtension.Basic': (
      theorems: 138,
      definitions: 25,
    ),
    'Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone': (
      theorems: 62,
      definitions: 14,
    ),
    // 4 refused.
    'Mathlib.CategoryTheory.Limits.Shapes.Reflexive': (
      theorems: 77,
      definitions: 8,
    ),
    // 7 refused.
    'Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers': (
      theorems: 77,
      definitions: 5,
    ),
    'Mathlib.CategoryTheory.Limits.VanKampen': (theorems: 37, definitions: 3),
    // 4 refused.
    'Mathlib.CategoryTheory.Localization.Monoidal.Basic': (
      theorems: 44,
      definitions: 4,
    ),
    // 18 refused. 4 before 0.157.0.
    'Mathlib.CategoryTheory.Monoidal.Cartesian.Over': (
      theorems: 51,
      definitions: 0,
    ),
    // None refused. 92 before 0.158.0.
    'Mathlib.CategoryTheory.Sites.Grothendieck': (theorems: 93, definitions: 7),
    // 2 refused.
    'Mathlib.CategoryTheory.Sites.Sieves.Presieve': (
      theorems: 51,
      definitions: 8,
    ),
    // 8 refused.
    'Mathlib.CategoryTheory.Triangulated.TStructure.ETrunc': (
      theorems: 65,
      definitions: 7,
    ),
    'Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT': (
      theorems: 65,
      definitions: 11,
    ),
    // 13 refused. 40 before 0.157.0.
    'Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality': (
      theorems: 95,
      definitions: 0,
    ),
  });
}
