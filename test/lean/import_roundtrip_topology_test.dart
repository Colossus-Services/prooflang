// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the topology modules and of the
/// primes' definitions, added in 0.131.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Topology.Basic': (theorems: 44, definitions: 0),
    // 12 before 0.131.0: the bare `nhds` of `pure_le_nhds` was an extern of
    // that very name, which shadowed the prelude's in all the others.
    'Mathlib.Topology.Neighborhoods': (theorems: 80, definitions: 0),
    'Mathlib.Topology.Closure': (theorems: 145, definitions: 1),
    'Mathlib.Topology.Continuous': (theorems: 65, definitions: 0),
    // None refused. Those about `Fin.cons` were before 0.147.0 (a numeral at an
    // instance built from the arguments), about `snoc` and `insertNth` before
    // 0.145.0.
    'Mathlib.Topology.ContinuousOn': (theorems: 176, definitions: 0),
    // None refused. 129 before 0.135.0: membership at a subtype's coercion; 135
    // before 0.159.0: `inferInstance`.
    'Mathlib.Topology.NhdsWithin': (theorems: 137, definitions: 0),
    'Mathlib.Topology.ClusterPt': (theorems: 78, definitions: 0),
    // 15 before 0.131.0, as Mathlib's general `Prime` shadowed `Nat.Prime`.
    'Mathlib.Data.Nat.Prime.Defs': (theorems: 64, definitions: 6),
  });
}
