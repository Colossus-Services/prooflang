// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on diameters, completely
/// regular and compactly generated spaces, valued rings, alternating maps, star
/// subalgebras, filters closed under intersections, and successors and
/// cardinalities, added in 0.159.0.
void main() {
  roundTripSuite(const {
    // 1 refused.
    'Mathlib.Order.Filter.CardinalInter': (theorems: 42, definitions: 0),
    // None refused.
    'Mathlib.Order.SuccPred.CompleteLinearOrder': (
      theorems: 38,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.SetTheory.Cardinal.HasCardinalLT': (theorems: 22, definitions: 1),
    // None refused.
    'Mathlib.Topology.Algebra.Module.Alternating.Topology': (
      theorems: 30,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.Topology.Algebra.StarSubalgebra': (theorems: 26, definitions: 1),
    // None refused.
    'Mathlib.Topology.Algebra.Valued.LocallyCompact': (
      theorems: 25,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.Topology.Compactness.CompactlyCoherentSpace': (
      theorems: 27,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.Topology.EMetricSpace.Diam': (theorems: 25, definitions: 1),
    // None refused.
    'Mathlib.Topology.Separation.CompletelyRegular': (
      theorems: 28,
      definitions: 0,
    ),
  });
}
