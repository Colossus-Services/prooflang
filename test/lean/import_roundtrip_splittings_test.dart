// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on split simplicial objects,
/// simplicial sets and their fundamental groupoid, the homology sequence of a
/// derived category, spectra of rings, reduced and integral schemes, and orders
/// of vanishing, added in 0.159.0.
void main() {
  roundTripSuite(const {
    // 4 refused.
    'Mathlib.Algebra.Homology.DerivedCategory.HomologySequence': (
      theorems: 31,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.Algebra.Homology.Embedding.Extend': (theorems: 30, definitions: 1),
    // None refused.
    'Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic': (
      theorems: 23,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.AlgebraicGeometry.Properties': (theorems: 30, definitions: 0),
    // 12 refused.
    'Mathlib.AlgebraicGeometry.Spec': (theorems: 35, definitions: 0),
    // None refused.
    'Mathlib.AlgebraicTopology.SimplicialObject.Split': (
      theorems: 61,
      definitions: 9,
    ),
    // 3 refused.
    'Mathlib.AlgebraicTopology.SimplicialSet.Basic': (
      theorems: 31,
      definitions: 0,
    ),
    // 7 refused.
    'Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic': (
      theorems: 25,
      definitions: 0,
    ),
  });
}
