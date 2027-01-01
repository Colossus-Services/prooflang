// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on compact sets, open
/// subgroups, topological rings and uniform groups, continuous maps, proper
/// maps, Lipschitz maps, the unit interval and Urysohn's lemma, added in
/// 0.148.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Topology.Algebra.Group.Pointwise': (theorems: 108, definitions: 0),
    'Mathlib.Topology.Algebra.IsUniformGroup.Defs': (
      theorems: 126,
      definitions: 0,
    ),
    'Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap': (
      theorems: 62,
      definitions: 0,
    ),
    // 2 refused.
    'Mathlib.Topology.Algebra.OpenSubgroup': (theorems: 126, definitions: 4),
    'Mathlib.Topology.Algebra.Ring.Basic': (theorems: 59, definitions: 1),
    'Mathlib.Topology.Connected.TotallyDisconnected': (
      theorems: 50,
      definitions: 2,
    ),
    // 4 refused. 94 before 0.157.0.
    'Mathlib.Topology.ContinuousMap.Algebra': (theorems: 95, definitions: 1),
    // 1 refused.
    'Mathlib.Topology.ContinuousMap.Basic': (theorems: 71, definitions: 5),
    'Mathlib.Topology.ContinuousMap.Compact': (theorems: 62, definitions: 1),
    'Mathlib.Topology.Maps.Proper.Basic': (theorems: 36, definitions: 0),
    'Mathlib.Topology.MetricSpace.Lipschitz': (theorems: 54, definitions: 0),
    'Mathlib.Topology.Sets.Compacts': (theorems: 144, definitions: 9),
    // 1 refused. 84 before 0.151.0.
    'Mathlib.Topology.UnitInterval': (theorems: 87, definitions: 2),
    'Mathlib.Topology.UrysohnsLemma': (theorems: 40, definitions: 1),
  });
}
