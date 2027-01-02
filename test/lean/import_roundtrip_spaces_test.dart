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
    // None refused. 131 before 0.135.0: membership at an instance its
    // collection's type fixes; 134 before 0.140.0, without its `Quotient`s.
    'Mathlib.Topology.Bases': (theorems: 136, definitions: 4),
    // 9 refused, about `Fin.cons` and the like, which read back with another
    // meaning. 228 before 0.135.0, as `Bases`; 243 before 0.159.0, without two
    // at an `inferInstance`.
    // 3 definitions before 0.142.0: `ULift(X)`'s topology is an extern, as
    // it states its universe levels.
    'Mathlib.Topology.Constructions': (theorems: 245, definitions: 2),
    'Mathlib.Topology.Inseparable': (theorems: 168, definitions: 5),
    // Its theorems on `⨅ i, t i` and `sInf T` of topologies state them. None
    // refused. 182 before 0.151.0, without `nhds_mkOfNhds_filterBasis`.
    'Mathlib.Topology.Order': (theorems: 183, definitions: 2),
    'Mathlib.Topology.Order.IntermediateValue': (theorems: 126, definitions: 0),
    'Mathlib.Topology.Order.OrderClosed': (theorems: 184, definitions: 0),
    // 1 refused: `R1Space.sInf`. 186 before 0.139.0, without `0` and `1` where
    // two instances may provide them.
    'Mathlib.Topology.Separation.Basic': (theorems: 188, definitions: 0),
    'Mathlib.Topology.Separation.Hausdorff': (theorems: 96, definitions: 1),
  });
}
