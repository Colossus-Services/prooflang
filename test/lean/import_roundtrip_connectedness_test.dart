// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on paths and connected
/// sets, open partial homeomorphisms, uniform convergence, metric and ordered
/// spaces, and topological groups and algebras, added in 0.150.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Order.Filter.Finite': (theorems: 69, definitions: 0),
    'Mathlib.Order.LiminfLimsup': (theorems: 186, definitions: 6),
    // 3 refused.
    'Mathlib.Topology.Algebra.Algebra': (theorems: 88, definitions: 4),
    // None refused. 149 before 0.157.0.
    'Mathlib.Topology.Algebra.ContinuousMonoidHom': (
      theorems: 151,
      definitions: 14,
    ),
    'Mathlib.Topology.Algebra.GroupWithZero': (theorems: 51, definitions: 0),
    'Mathlib.Topology.Algebra.MulAction': (theorems: 73, definitions: 0),
    'Mathlib.Topology.Algebra.Order.Field': (theorems: 47, definitions: 0),
    'Mathlib.Topology.Algebra.Support': (theorems: 125, definitions: 4),
    'Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology': (
      theorems: 43,
      definitions: 0,
    ),
    'Mathlib.Topology.Bornology.Basic': (theorems: 58, definitions: 2),
    'Mathlib.Topology.Clopen': (theorems: 31, definitions: 0),
    // None refused. 29 before 0.151.0.
    'Mathlib.Topology.Compactification.StoneCech': (
      theorems: 31,
      definitions: 6,
    ),
    'Mathlib.Topology.Connected.PathConnected': (theorems: 111, definitions: 9),
    'Mathlib.Topology.Constructions.SumProd': (theorems: 185, definitions: 2),
    'Mathlib.Topology.MetricSpace.PiNat': (theorems: 83, definitions: 4),
    'Mathlib.Topology.MetricSpace.Thickening': (theorems: 96, definitions: 2),
    // 1 refused. 37 before 0.159.0.
    'Mathlib.Topology.OpenPartialHomeomorph.Composition': (
      theorems: 42,
      definitions: 0,
    ),
    'Mathlib.Topology.OpenPartialHomeomorph.Continuity': (
      theorems: 28,
      definitions: 0,
    ),
    'Mathlib.Topology.Order.DenselyOrdered': (theorems: 56, definitions: 0),
    'Mathlib.Topology.Order.Monotone': (theorems: 65, definitions: 0),
    // None refused. 84 before 0.151.0.
    'Mathlib.Topology.Path': (theorems: 86, definitions: 4),
    'Mathlib.Topology.Sequences': (theorems: 40, definitions: 0),
    // 4 refused. 23 before 0.159.0.
    'Mathlib.Topology.UniformSpace.CompactConvergence': (
      theorems: 25,
      definitions: 1,
    ),
    'Mathlib.Topology.UniformSpace.Equicontinuity': (
      theorems: 121,
      definitions: 6,
    ),
    // None refused. 77 before 0.151.0.
    'Mathlib.Topology.UniformSpace.UniformConvergenceTopology': (
      theorems: 78,
      definitions: 10,
    ),
    'Mathlib.Topology.UniformSpace.UniformEmbedding': (
      theorems: 80,
      definitions: 0,
    ),
  });
}
