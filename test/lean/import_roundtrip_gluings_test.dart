// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on gluings of metric spaces,
/// contracting maps, dilations, completions and separation of uniform spaces,
/// local homeomorphisms, locally closed sets, restricted products, asymptotic
/// cones, flows and topological entropy, added in 0.155.0.
void main() {
  roundTripSuite(const {
    // 1 refused.
    'Mathlib.Dynamics.Flow': (theorems: 50, definitions: 6),
    'Mathlib.Dynamics.TopologicalEntropy.NetEntropy': (
      theorems: 36,
      definitions: 4,
    ),
    'Mathlib.Topology.Algebra.AsymptoticCone': (theorems: 36, definitions: 1),
    // None refused. 39 before 0.159.0.
    'Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace': (
      theorems: 42,
      definitions: 0,
    ),
    'Mathlib.Topology.Bornology.Absorbs': (theorems: 46, definitions: 2),
    // 5 refused.
    'Mathlib.Topology.Category.Profinite.Nobeling.Successor': (
      theorems: 33,
      definitions: 11,
    ),
    'Mathlib.Topology.Filter': (theorems: 38, definitions: 0),
    'Mathlib.Topology.IsLocalHomeomorph': (theorems: 39, definitions: 3),
    'Mathlib.Topology.LocallyClosed': (theorems: 51, definitions: 0),
    'Mathlib.Topology.MetricSpace.Contracting': (theorems: 37, definitions: 3),
    'Mathlib.Topology.MetricSpace.DilationEquiv': (
      theorems: 49,
      definitions: 1,
    ),
    'Mathlib.Topology.MetricSpace.Gluing': (theorems: 27, definitions: 2),
    'Mathlib.Topology.MetricSpace.Pseudo.Constructions': (
      theorems: 44,
      definitions: 1,
    ),
    'Mathlib.Topology.UniformSpace.AbstractCompletion': (
      theorems: 41,
      definitions: 4,
    ),
    'Mathlib.Topology.UniformSpace.LocallyUniformConvergence': (
      theorems: 43,
      definitions: 2,
    ),
    'Mathlib.Topology.UniformSpace.Separation': (theorems: 37, definitions: 0),
  });
}
