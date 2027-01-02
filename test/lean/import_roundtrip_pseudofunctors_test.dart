// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on pseudofunctors and Kan
/// extensions in a bicategory, abelian and Galois categories, gluing and descent
/// data, formal coproducts, quotient categories and topological
/// representations, added in 0.159.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.CategoryTheory.Abelian.Basic': (theorems: 68, definitions: 2),
    // 24 refused. 44 before 0.160.0, 66 before 0.162.0.
    'Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor': (
      theorems: 86,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Bicategory.Kan.IsKan': (
      theorems: 32,
      definitions: 36,
    ),
    // None refused. 41 before 0.160.0, 61 before 0.162.0.
    'Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor': (
      theorems: 69,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Galois.Basic': (theorems: 42, definitions: 1),
    // None refused.
    'Mathlib.CategoryTheory.GlueData': (theorems: 60, definitions: 3),
    // 19 refused. 23 before 0.160.0.
    'Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic': (
      theorems: 62,
      definitions: 5,
    ),
    // 1 refused.
    'Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts': (
      theorems: 52,
      definitions: 7,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Limits.Shapes.RegularMono': (
      theorems: 48,
      definitions: 19,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Localization.SmallHom': (
      theorems: 25,
      definitions: 1,
    ),
    // 10 refused.
    'Mathlib.CategoryTheory.Quotient': (theorems: 32, definitions: 2),
    // 3 refused. 57 before 0.160.0.
    'Mathlib.CategoryTheory.Sites.Descent.DescentData': (
      theorems: 63,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Subobject.FactorThru': (
      theorems: 25,
      definitions: 3,
    ),
    // 7 refused.
    'Mathlib.RepresentationTheory.Continuous.TopRep': (
      theorems: 23,
      definitions: 1,
    ),
  });
}
