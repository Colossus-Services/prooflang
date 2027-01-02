// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on semicontinuous set
/// maps, constructible sets, one-sided limits, topological modules, valuation
/// topologies, functions of compact support and topological entropy, added in
/// 0.153.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Dynamics.TopologicalEntropy.CoverEntropy': (
      theorems: 50,
      definitions: 6,
    ),
    'Mathlib.Topology.Algebra.Group.Neighborhood': (
      theorems: 54,
      definitions: 0,
    ),
    'Mathlib.Topology.Algebra.InfiniteSum.NatInt': (
      theorems: 111,
      definitions: 0,
    ),
    'Mathlib.Topology.Algebra.Module.ClosedSubmodule': (
      theorems: 62,
      definitions: 1,
    ),
    'Mathlib.Topology.Algebra.Module.Complement': (
      theorems: 84,
      definitions: 2,
    ),
    // 2 refused. 27 before 0.157.0.
    'Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict': (
      theorems: 29,
      definitions: 1,
    ),
    // None refused. 32 before 0.159.0.
    'Mathlib.Topology.Algebra.Module.ModuleTopology': (
      theorems: 34,
      definitions: 0,
    ),
    'Mathlib.Topology.Algebra.Order.Floor': (theorems: 33, definitions: 0),
    'Mathlib.Topology.Algebra.UniformConvergence': (
      theorems: 58,
      definitions: 0,
    ),
    'Mathlib.Topology.Algebra.Valued.ValuationTopology': (
      theorems: 28,
      definitions: 0,
    ),
    // 6 refused.
    'Mathlib.Topology.Algebra.Valued.WithVal': (theorems: 89, definitions: 1),
    'Mathlib.Topology.Constructible': (theorems: 71, definitions: 3),
    'Mathlib.Topology.ContinuousMap.CompactlySupported': (
      theorems: 78,
      definitions: 1,
    ),
    // 2 refused.
    'Mathlib.Topology.LocallyFinsupp': (theorems: 79, definitions: 1),
    'Mathlib.Topology.Order.Compact': (theorems: 73, definitions: 0),
    'Mathlib.Topology.Order.LeftRightLim': (theorems: 58, definitions: 0),
    'Mathlib.Topology.Order.LowerUpperTopology': (theorems: 63, definitions: 8),
    'Mathlib.Topology.Order.MonotoneContinuity': (theorems: 25, definitions: 0),
    'Mathlib.Topology.Semicontinuity.Hemicontinuity': (
      theorems: 66,
      definitions: 0,
    ),
    'Mathlib.Topology.UniformSpace.Closeds': (theorems: 103, definitions: 2),
  });
}
