// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on topological spaces:
/// their bases, constructions, order and separation, added in 0.134.0.
void main() {
  roundTripSuite(const {
    // 2 refused: `Quotient`s, which read back with another meaning. 131
    // before 0.135.0: membership at an instance its collection's type fixes.
    'Mathlib.Topology.Bases': (theorems: 134, definitions: 4),
    // 18 refused: about `Fin.cons` and the like, whose numerals are at an
    // instance built from the arguments (15), `inferInstance` (2), and
    // `DenseRange.quotient`. 228 before 0.135.0, as `Bases`.
    'Mathlib.Topology.Constructions': (theorems: 236, definitions: 3),
    'Mathlib.Topology.Inseparable': (theorems: 168, definitions: 5),
    // Its theorems on `⨅ i, t i` and `sInf T` of topologies state them. 1
    // refused: `nhds_mkOfNhds_filterBasis`.
    'Mathlib.Topology.Order': (theorems: 182, definitions: 2),
    'Mathlib.Topology.Order.IntermediateValue': (theorems: 126, definitions: 0),
    'Mathlib.Topology.Order.OrderClosed': (theorems: 184, definitions: 0),
    // 3 refused: `0` and `1` where two instances may provide them (2), and
    // `R1Space.sInf`.
    'Mathlib.Topology.Separation.Basic': (theorems: 186, definitions: 0),
    'Mathlib.Topology.Separation.Hausdorff': (theorems: 96, definitions: 1),
  });
}
