// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on metric spaces, added
/// in 0.141.0. Those on uniform spaces are in
/// `import_roundtrip_uniform_test.dart`: test files run in parallel.
void main() {
  roundTripSuite(const {
    'Mathlib.Topology.EMetricSpace.Defs': (theorems: 123, definitions: 4),
    'Mathlib.Topology.EMetricSpace.Lipschitz': (theorems: 78, definitions: 4),
    'Mathlib.Topology.MetricSpace.Pseudo.Defs': (theorems: 223, definitions: 5),
    // None refused: `|x|` beside another instance is stated.
    'Mathlib.Topology.MetricSpace.Bounded': (theorems: 105, definitions: 1),
    'Mathlib.Topology.MetricSpace.HausdorffDistance': (
      theorems: 113,
      definitions: 5,
    ),
    // None refused. 154 before 0.162.0, without
    // `IsometryEquiv.piFinTwo_symm_apply`.
    'Mathlib.Topology.MetricSpace.Isometry': (theorems: 155, definitions: 6),
  });
}
