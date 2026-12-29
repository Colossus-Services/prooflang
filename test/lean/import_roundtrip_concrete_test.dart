// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the categories of
/// groups, rings, modules and topological spaces, homology, simplicial objects
/// and more of category theory, added in 0.148.0.
void main() {
  roundTripSuite(const {
    // What these still refuse is most often about `forget₂`, a functor to
    // another concrete category, whose values are not seen through.
    // 10 refused.
    'Mathlib.Algebra.Category.Grp.Basic': (theorems: 129, definitions: 9),
    // 7 refused. 55 before 0.152.0.
    'Mathlib.Algebra.Category.ModuleCat.Basic': (theorems: 63, definitions: 3),
    // 18 refused. 28 before 0.150.0; 29 before 0.152.0, without the elements of
    // a module with its scalars restricted.
    'Mathlib.Algebra.Category.ModuleCat.ChangeOfRings': (
      theorems: 59,
      definitions: 0,
    ),
    // 12 refused.
    'Mathlib.Algebra.Category.MonCat.Basic': (theorems: 130, definitions: 8),
    // 5 refused.
    'Mathlib.Algebra.Category.Ring.Basic': (theorems: 100, definitions: 12),
    // 11 refused. 87 before 0.152.0.
    'Mathlib.Algebra.Homology.Homotopy': (theorems: 88, definitions: 5),
    'Mathlib.Algebra.Homology.QuasiIso': (theorems: 42, definitions: 1),
    // 1 refused. 161 before 0.149.0.
    'Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex': (
      theorems: 168,
      definitions: 8,
    ),
    // 14 refused. 35 before 0.152.0.
    'Mathlib.Algebra.Homology.ShortComplex.ModuleCat': (
      theorems: 38,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.AlgebraicGeometry.PullbackCarrier': (theorems: 49, definitions: 1),
    // 7 refused. 91 before 0.149.0.
    'Mathlib.AlgebraicTopology.SimplexCategory.Basic': (
      theorems: 92,
      definitions: 8,
    ),
    // 13 refused. 122 before 0.149.0, 172 before 0.150.0.
    'Mathlib.AlgebraicTopology.SimplicialObject.Basic': (
      theorems: 173,
      definitions: 27,
    ),
    // 9 refused. 100 before 0.149.0.
    'Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex': (
      theorems: 103,
      definitions: 2,
    ),
    'Mathlib.CategoryTheory.Adjunction.Mates': (theorems: 42, definitions: 1),
    // 50 refused, on natural transformations as the arrows of `Cat`'s arrows.
    // 21 before 0.149.0, 22 before 0.150.0.
    'Mathlib.CategoryTheory.Category.Cat': (theorems: 27, definitions: 3),
    // None refused. 48 before 0.149.0.
    'Mathlib.CategoryTheory.Filtered.Final': (theorems: 49, definitions: 0),
    'Mathlib.CategoryTheory.Limits.Preserves.Basic': (
      theorems: 105,
      definitions: 4,
    ),
    // 4 refused. 134 before 0.149.0, 136 before 0.150.0.
    'Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts': (
      theorems: 142,
      definitions: 2,
    ),
    // None refused. 40 before 0.150.0.
    'Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products': (
      theorems: 42,
      definitions: 4,
    ),
    'Mathlib.CategoryTheory.MorphismProperty.Composition': (
      theorems: 58,
      definitions: 2,
    ),
    // 1 refused.
    'Mathlib.CategoryTheory.Shift.CommShift': (theorems: 78, definitions: 3),
    // 24 refused.
    'Mathlib.CategoryTheory.Sites.Over': (theorems: 29, definitions: 1),
    'Mathlib.Topology.Category.TopCat.Basic': (theorems: 41, definitions: 3),
  });
}
