// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on uniform spaces and
/// compactness, added in 0.141.0. Those on metric spaces are in
/// `import_roundtrip_metric_test.dart`: test files run in parallel.
void main() {
  roundTripSuite(const {
    // 1 refused: `UniformSpace.Core.mkOfBasis`.
    'Mathlib.Topology.UniformSpace.Defs': (theorems: 110, definitions: 4),
    // None refused. 5 definitions before 0.142.0: `ULift(α)`'s uniformity is
    // an extern, as it states its universe levels.
    'Mathlib.Topology.UniformSpace.Basic': (theorems: 172, definitions: 4),
    // 4 refused: a filter's limit or an ultrafilter, read with another
    // meaning.
    'Mathlib.Topology.UniformSpace.Cauchy': (theorems: 135, definitions: 7),
    'Mathlib.Topology.UniformSpace.UniformConvergence': (
      theorems: 78,
      definitions: 5,
    ),
    // 2 refused: `isCompact_iff_ultrafilter_le_nhds'` and the one it is
    // made of.
    'Mathlib.Topology.Compactness.Compact': (theorems: 166, definitions: 0),
  });
}
