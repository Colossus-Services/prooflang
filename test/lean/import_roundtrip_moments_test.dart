// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on variance, probability
/// mass functions and compositions of kernels, formal languages, partial
/// recursive codes, definable sets and distances in graphs, added in 0.152.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Combinatorics.SimpleGraph.Metric': (theorems: 71, definitions: 3),
    // 4 refused. 41 before 0.157.0.
    'Mathlib.Computability.Language': (theorems: 62, definitions: 1),
    // 4 refused.
    'Mathlib.Computability.PartrecCode': (theorems: 50, definitions: 2),
    // None refused. 70 before 0.159.0.
    'Mathlib.ModelTheory.Definability': (theorems: 76, definitions: 6),
    'Mathlib.Probability.Kernel.Composition.CompProd': (
      theorems: 44,
      definitions: 0,
    ),
    'Mathlib.Probability.Kernel.Composition.IntegralCompProd': (
      theorems: 48,
      definitions: 0,
    ),
    'Mathlib.Probability.Moments.Variance': (theorems: 62, definitions: 2),
    'Mathlib.Probability.ProbabilityMassFunction.Basic': (
      theorems: 50,
      definitions: 1,
    ),
    'Mathlib.Probability.ProbabilityMassFunction.Constructions': (
      theorems: 42,
      definitions: 2,
    ),
  });
}
