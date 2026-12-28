// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on topological algebra:
/// continuous operations, infinite sums and continuous linear maps, added in
/// 0.141.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Topology.Algebra.Monoid': (theorems: 224, definitions: 4),
    'Mathlib.Topology.Algebra.InfiniteSum.Basic': (
      theorems: 226,
      definitions: 0,
    ),
    // None refused: `|x|` beside another instance is stated.
    'Mathlib.Topology.Algebra.InfiniteSum.Order': (
      theorems: 133,
      definitions: 0,
    ),
    // 3 refused, which read back with another meaning. 161 before 0.148.0.
    'Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic': (
      theorems: 162,
      definitions: 5,
    ),
    'Mathlib.Topology.Instances.ENNReal.Lemmas': (
      theorems: 136,
      definitions: 1,
    ),
  });
}
