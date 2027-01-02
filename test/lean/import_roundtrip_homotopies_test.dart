// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on homotopies, coverings,
/// semicontinuity, completions, topological groups and infinite sums, added
/// in 0.151.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Topology.Algebra.Group.Basic': (theorems: 94, definitions: 0),
    'Mathlib.Topology.Algebra.InfiniteSum.Constructions': (
      theorems: 77,
      definitions: 0,
    ),
    'Mathlib.Topology.Algebra.InfiniteSum.Ring': (theorems: 42, definitions: 0),
    'Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible': (
      theorems: 35,
      definitions: 2,
    ),
    'Mathlib.Topology.Connected.Clopen': (theorems: 55, definitions: 1),
    // 4 refused.
    'Mathlib.Topology.ContinuousMap.ContinuousMapZero': (
      theorems: 45,
      definitions: 0,
    ),
    // 10 refused. 18 before 0.162.0.
    'Mathlib.Topology.ContinuousMap.StoneWeierstrass': (
      theorems: 26,
      definitions: 0,
    ),
    // 2 refused.
    'Mathlib.Topology.Covering.Quotient': (theorems: 68, definitions: 1),
    'Mathlib.Topology.EMetricSpace.Basic': (theorems: 36, definitions: 0),
    'Mathlib.Topology.Homotopy.Basic': (theorems: 87, definitions: 7),
    // 2 refused. 44 before 0.159.0.
    'Mathlib.Topology.Homotopy.Path': (theorems: 45, definitions: 6),
    'Mathlib.Topology.Order.AtTopBotIxx': (theorems: 26, definitions: 0),
    'Mathlib.Topology.Order.LiminfLimsup': (theorems: 66, definitions: 0),
    'Mathlib.Topology.Order.UpperLowerSetTopology': (
      theorems: 62,
      definitions: 10,
    ),
    'Mathlib.Topology.Semicontinuity.Basic': (theorems: 192, definitions: 0),
    'Mathlib.Topology.Semicontinuity.Defs': (theorems: 191, definitions: 4),
    'Mathlib.Topology.UniformSpace.Completion': (theorems: 62, definitions: 5),
    // None refused. 75 before 0.162.0.
    'Mathlib.Topology.UniformSpace.Equiv': (theorems: 76, definitions: 7),
  });
}
