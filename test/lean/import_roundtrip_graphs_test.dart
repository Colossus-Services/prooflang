// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on Turán's theorem and
/// operations on graphs, dual matroids, the Akra–Bazzi theorem, relative
/// computability, enumerated types, finite sets, normal functions, order types,
/// cofinalities, bicategories, locally Cartesian closed categories and locally
/// surjective maps of presheaves, added in 0.156.0.
void main() {
  roundTripSuite(const {
    // 2 refused.
    'Mathlib.CategoryTheory.Bicategory.CatEnriched': (
      theorems: 34,
      definitions: 1,
    ),
    'Mathlib.CategoryTheory.Bicategory.Extension': (
      theorems: 88,
      definitions: 20,
    ),
    'Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso': (
      theorems: 40,
      definitions: 0,
    ),
    // 7 refused. 16 before 0.157.0, 59 before 0.159.0, 60 before 0.160.0.
    'Mathlib.CategoryTheory.LocallyCartesianClosed.Over': (
      theorems: 62,
      definitions: 2,
    ),
    'Mathlib.CategoryTheory.Sites.LocallySurjective': (
      theorems: 41,
      definitions: 2,
    ),
    'Mathlib.Combinatorics.Matroid.Dual': (theorems: 36, definitions: 1),
    'Mathlib.Combinatorics.SimpleGraph.DeleteEdges': (
      theorems: 33,
      definitions: 1,
    ),
    // None refused. 33 before 0.162.0.
    'Mathlib.Combinatorics.SimpleGraph.Extremal.Turan': (
      theorems: 34,
      definitions: 1,
    ),
    'Mathlib.Combinatorics.SimpleGraph.Operations': (
      theorems: 34,
      definitions: 1,
    ),
    'Mathlib.Combinatorics.SimpleGraph.Sum': (theorems: 45, definitions: 3),
    'Mathlib.Computability.AkraBazzi.GrowsPolynomially': (
      theorems: 31,
      definitions: 1,
    ),
    'Mathlib.Computability.RecursiveIn': (theorems: 32, definitions: 4),
    // 4 refused.
    'Mathlib.Data.FinEnum': (theorems: 28, definitions: 6),
    // 1 refused.
    'Mathlib.Data.Finset.Dedup': (theorems: 32, definitions: 3),
    'Mathlib.Data.Finset.Lattice.Lemmas': (theorems: 30, definitions: 0),
    'Mathlib.Data.Finset.Piecewise': (theorems: 30, definitions: 1),
    'Mathlib.Data.Set.Semiring': (theorems: 57, definitions: 2),
    'Mathlib.Logic.Equiv.Option': (theorems: 38, definitions: 2),
    'Mathlib.Order.Interval.Set.WithBotTop': (theorems: 58, definitions: 0),
    'Mathlib.Order.IsNormal': (theorems: 33, definitions: 0),
    'Mathlib.Order.Types.Defs': (theorems: 31, definitions: 1),
    'Mathlib.SetTheory.Cardinal.Cofinality.Basic': (
      theorems: 31,
      definitions: 1,
    ),
  });
}
