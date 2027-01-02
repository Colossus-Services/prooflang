// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on products of standard
/// simplices, the nerve's and the singular set's adjunctions, the Dold–Kan
/// projections, cofiltered systems, colimits of types and transformations of
/// cospans of categories, added in 0.162.0.
void main() {
  roundTripSuite(const {
    // 6 refused.
    'Mathlib.AlgebraicTopology.DoldKan.PInfty': (theorems: 26, definitions: 0),
    // None refused.
    'Mathlib.AlgebraicTopology.SimplexCategory.DeltaZeroIter': (
      theorems: 33,
      definitions: 0,
    ),
    // 21 refused, 20 of which cite a private proof of the module.
    'Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction': (
      theorems: 14,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex': (
      theorems: 20,
      definitions: 0,
    ),
    // 2 refused.
    'Mathlib.AlgebraicTopology.SimplicialSet.TopAdj': (
      theorems: 23,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.CategoryTheory.CofilteredSystem': (theorems: 27, definitions: 2),
    // 58 refused.
    'Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.CatCospanTransform':
        (theorems: 46, definitions: 1),
    // None refused.
    'Mathlib.CategoryTheory.Limits.Types.ColimitType': (
      theorems: 41,
      definitions: 4,
    ),
  });
}
