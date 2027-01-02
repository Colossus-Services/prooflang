// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on Polish, Noetherian and
/// compactly generated spaces, the space of closed sets, topologies by a basis at
/// zero and linear ones, polynomials as continuous functions, ideals of
/// continuous functions and bounded sets of a product, added in 0.162.0.
void main() {
  roundTripSuite(const {
    // 1 refused.
    'Mathlib.Topology.Algebra.FilterBasis': (theorems: 55, definitions: 2),
    // None refused in the others.
    'Mathlib.Topology.Algebra.LinearTopology': (theorems: 22, definitions: 0),
    'Mathlib.Topology.Algebra.Polynomial': (theorems: 21, definitions: 0),
    'Mathlib.Topology.Bornology.Constructions': (theorems: 23, definitions: 0),
    'Mathlib.Topology.Compactness.CompactlyGeneratedSpace': (
      theorems: 24,
      definitions: 0,
    ),
    'Mathlib.Topology.ContinuousMap.Ideals': (theorems: 23, definitions: 2),
    'Mathlib.Topology.Convenient.GeneratedBy': (theorems: 27, definitions: 1),
    'Mathlib.Topology.MetricSpace.Closeds': (theorems: 25, definitions: 0),
    'Mathlib.Topology.MetricSpace.Polish': (theorems: 23, definitions: 2),
    'Mathlib.Topology.NoetherianSpace': (theorems: 25, definitions: 0),
  });
}
