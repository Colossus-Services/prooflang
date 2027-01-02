// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the kernel of the
/// neighbourhoods, Baire spaces, locally finite families, partial
/// homeomorphisms, uniform convergence, thickened indicators, the
/// Gromov–Hausdorff distance, completions at a valuation, polynomials' limits,
/// faces of cones and manifolds' groupoids, added in 0.156.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Geometry.Convex.Cone.Face.Basic': (theorems: 34, definitions: 0),
    // 1 refused. 22 before 0.159.0.
    'Mathlib.Geometry.Manifold.HasGroupoid': (theorems: 35, definitions: 1),
    'Mathlib.Topology.Algebra.Module.Spaces.UniformConvergenceCLM': (
      theorems: 43,
      definitions: 0,
    ),
    'Mathlib.Topology.Algebra.Order.Polynomial': (theorems: 31, definitions: 0),
    'Mathlib.Topology.Algebra.ValuativeRel.Completion': (
      theorems: 31,
      definitions: 0,
    ),
    'Mathlib.Topology.Baire.Lemmas': (theorems: 32, definitions: 0),
    'Mathlib.Topology.LocallyFinite': (theorems: 31, definitions: 1),
    // 10 refused.
    'Mathlib.Topology.MetricSpace.GromovHausdorffRealized': (
      theorems: 3,
      definitions: 0,
    ),
    'Mathlib.Topology.MetricSpace.ThickenedIndicator': (
      theorems: 34,
      definitions: 1,
    ),
    'Mathlib.Topology.MetricSpace.UniformConvergence': (
      theorems: 31,
      definitions: 0,
    ),
    'Mathlib.Topology.NhdsKer': (theorems: 31, definitions: 0),
    // None refused. 44 before 0.157.0.
    'Mathlib.Topology.PartialHomeomorph.Defs': (theorems: 45, definitions: 3),
  });
}
