// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on perpendicular bisectors,
/// the south pole of a triangle, metric spaces and their covers, the Cantor set
/// and partial homeomorphisms, added in 0.158.0.
void main() {
  roundTripSuite(const {
    // None refused. 19 before 0.159.0, 22 before 0.162.0.
    'Mathlib.Geometry.Euclidean.Incenter.SouthPole': (
      theorems: 25,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.Geometry.Euclidean.PerpBisector': (theorems: 24, definitions: 0),
    // None refused.
    'Mathlib.Topology.Instances.CantorSet': (theorems: 26, definitions: 6),
    // None refused.
    'Mathlib.Topology.Instances.Real.Lemmas': (theorems: 20, definitions: 0),
    // None refused.
    'Mathlib.Topology.MetricSpace.Cover': (theorems: 31, definitions: 0),
    // None refused.
    'Mathlib.Topology.MetricSpace.Defs': (theorems: 26, definitions: 0),
    // None refused.
    'Mathlib.Topology.MetricSpace.Pseudo.Pi': (theorems: 24, definitions: 0),
    // None refused.
    'Mathlib.Topology.PartialHomeomorph.Basic': (theorems: 39, definitions: 1),
  });
}
