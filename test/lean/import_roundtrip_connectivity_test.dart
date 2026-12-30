// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on connected, irreducible,
/// Lindelöf, σ-compact and discrete sets, inducing and quotient maps,
/// restricted products, continuous multilinear maps, bounded variation,
/// Hausdorff dimension, covering numbers and the Vietoris topology, added in
/// 0.154.0.
void main() {
  roundTripSuite(const {
    // 1 refused.
    'Mathlib.Topology.Algebra.Module.Alternating.Basic': (
      theorems: 83,
      definitions: 1,
    ),
    // 1 refused.
    'Mathlib.Topology.Algebra.Module.Multilinear.Basic': (
      theorems: 84,
      definitions: 3,
    ),
    'Mathlib.Topology.Algebra.RestrictedProduct.Basic': (
      theorems: 71,
      definitions: 2,
    ),
    'Mathlib.Topology.Compactness.Lindelof': (theorems: 103, definitions: 4),
    'Mathlib.Topology.Compactness.SigmaCompact': (theorems: 55, definitions: 4),
    'Mathlib.Topology.Connected.Basic': (theorems: 102, definitions: 4),
    // 3 refused.
    'Mathlib.Topology.DiscreteQuotient': (theorems: 51, definitions: 3),
    'Mathlib.Topology.DiscreteSubset': (theorems: 81, definitions: 2),
    'Mathlib.Topology.EMetricSpace.BoundedVariation': (
      theorems: 93,
      definitions: 3,
    ),
    'Mathlib.Topology.Irreducible': (theorems: 66, definitions: 3),
    'Mathlib.Topology.Maps.Basic': (theorems: 168, definitions: 0),
    'Mathlib.Topology.MetricSpace.CoveringNumbers': (
      theorems: 46,
      definitions: 5,
    ),
    'Mathlib.Topology.MetricSpace.HausdorffDimension': (
      theorems: 72,
      definitions: 0,
    ),
    'Mathlib.Topology.MetricSpace.Infsep': (theorems: 80, definitions: 2),
    'Mathlib.Topology.NhdsSet': (theorems: 48, definitions: 0),
    'Mathlib.Topology.Sets.VietorisTopology': (theorems: 127, definitions: 2),
  });
}
