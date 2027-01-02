// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on nerves and simplices of
/// simplicial sets, homotopies between bifibrant objects, the signs of a complex
/// of complexes and the exact sequences of `Ext`, added in 0.158.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Algebra.Homology.ComplexShapeSigns': (
      theorems: 45,
      definitions: 0,
    ),
    // 2 refused.
    'Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences': (
      theorems: 23,
      definitions: 0,
    ),
    // 12 refused.
    'Mathlib.AlgebraicTopology.ModelCategory.BifibrantObjectHomotopy': (
      theorems: 19,
      definitions: 0,
    ),
    // 13 refused.
    'Mathlib.AlgebraicTopology.SimplicialSet.CompStruct': (
      theorems: 38,
      definitions: 1,
    ),
    // 2 refused. 5 before 0.159.0.
    'Mathlib.AlgebraicTopology.SimplicialSet.Nerve': (
      theorems: 32,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices': (
      theorems: 34,
      definitions: 1,
    ),
  });
}
