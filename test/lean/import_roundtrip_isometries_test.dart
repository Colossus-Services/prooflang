// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on isometric actions,
/// dilations, Hölder and antilipschitz maps, uniform groups, continuous affine
/// maps, sober spaces and monotone convergence, added in 0.152.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Topology.AlexandrovDiscrete': (theorems: 42, definitions: 0),
    'Mathlib.Topology.Algebra.Algebra.Equiv': (theorems: 71, definitions: 0),
    'Mathlib.Topology.Algebra.ContinuousAffineEquiv': (
      theorems: 78,
      definitions: 6,
    ),
    'Mathlib.Topology.Algebra.ContinuousAffineMap': (
      theorems: 86,
      definitions: 0,
    ),
    'Mathlib.Topology.Algebra.InfiniteSum.Group': (
      theorems: 101,
      definitions: 0,
    ),
    'Mathlib.Topology.Algebra.IsUniformGroup.Basic': (
      theorems: 133,
      definitions: 0,
    ),
    'Mathlib.Topology.DenseEmbedding': (theorems: 57, definitions: 1),
    'Mathlib.Topology.EMetricSpace.VariationOnFromTo': (
      theorems: 38,
      definitions: 1,
    ),
    'Mathlib.Topology.GDelta.Basic': (theorems: 48, definitions: 4),
    'Mathlib.Topology.Instances.EReal.Lemmas': (theorems: 71, definitions: 0),
    'Mathlib.Topology.Instances.NNReal.Lemmas': (theorems: 44, definitions: 1),
    'Mathlib.Topology.MetricSpace.Antilipschitz': (
      theorems: 41,
      definitions: 2,
    ),
    'Mathlib.Topology.MetricSpace.Dilation': (theorems: 74, definitions: 2),
    'Mathlib.Topology.MetricSpace.Holder': (theorems: 63, definitions: 2),
    'Mathlib.Topology.MetricSpace.IsometricSMul': (
      theorems: 148,
      definitions: 0,
    ),
    'Mathlib.Topology.Order.IsLUB': (theorems: 62, definitions: 0),
    'Mathlib.Topology.Order.MonotoneConvergence': (
      theorems: 47,
      definitions: 0,
    ),
    'Mathlib.Topology.Sober': (theorems: 47, definitions: 4),
  });
}
