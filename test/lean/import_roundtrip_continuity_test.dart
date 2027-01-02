// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on bounded and locally
/// constant functions, ultrafilters, the one-point compactification, path
/// connectedness, ordered topologies, triangles and vector bundles, added in
/// 0.149.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Geometry.Euclidean.Triangle': (theorems: 34, definitions: 0),
    // None refused. 70 before 0.152.0, without a sum of sections at a point.
    'Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable': (
      theorems: 82,
      definitions: 0,
    ),
    'Mathlib.Order.Filter.EventuallyConst': (theorems: 53, definitions: 2),
    // None refused. 46 before 0.151.0.
    'Mathlib.Order.Filter.Ultrafilter.Defs': (theorems: 69, definitions: 2),
    'Mathlib.Topology.Algebra.InfiniteSum.Defs': (theorems: 52, definitions: 6),
    'Mathlib.Topology.Algebra.Module.Basic': (theorems: 35, definitions: 0),
    'Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd': (
      theorems: 58,
      definitions: 2,
    ),
    // None refused. 77 before 0.151.0, 78 before 0.162.0.
    'Mathlib.Topology.Compactification.OnePoint.Basic': (
      theorems: 79,
      definitions: 4,
    ),
    'Mathlib.Topology.Connected.LocallyPathConnected': (
      theorems: 49,
      definitions: 1,
    ),
    'Mathlib.Topology.ContinuousMap.Bounded.Basic': (
      theorems: 95,
      definitions: 4,
    ),
    'Mathlib.Topology.ContinuousMap.Bounded.Normed': (
      theorems: 81,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.Topology.ContinuousMap.ZeroAtInfty': (
      theorems: 44,
      definitions: 0,
    ),
    'Mathlib.Topology.Instances.Matrix': (theorems: 75, definitions: 0),
    'Mathlib.Topology.LocalAtTarget': (theorems: 29, definitions: 0),
    'Mathlib.Topology.LocallyConstant.Basic': (theorems: 93, definitions: 5),
    'Mathlib.Topology.Order.Lattice': (theorems: 70, definitions: 0),
    'Mathlib.Topology.Order.LeftRightNhds': (theorems: 78, definitions: 0),
  });
}
