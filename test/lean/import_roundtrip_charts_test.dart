// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on partial homeomorphisms,
/// coverings, CW complexes, extended charts of manifolds, vector fields and
/// bundles of linear maps, added in 0.153.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Geometry.Manifold.ContMDiff.Constructions': (
      theorems: 83,
      definitions: 0,
    ),
    'Mathlib.Geometry.Manifold.IsManifold.ExtChartAt': (
      theorems: 151,
      definitions: 3,
    ),
    // None refused. 195 before 0.158.0.
    'Mathlib.Geometry.Manifold.MFDeriv.Basic': (theorems: 198, definitions: 0),
    // 8 refused.
    'Mathlib.Geometry.Manifold.VectorBundle.Hom': (
      theorems: 22,
      definitions: 0,
    ),
    // 1 refused: `mpullback_mfderivWithin_apply_smul`, at an instance search
    // does not find.
    'Mathlib.Geometry.Manifold.VectorField.LieBracket': (
      theorems: 63,
      definitions: 2,
    ),
    // 4 refused.
    'Mathlib.Topology.CWComplex.Classical.Basic': (
      theorems: 193,
      definitions: 5,
    ),
    'Mathlib.Topology.Covering.Basic': (theorems: 63, definitions: 4),
    // 2 refused.
    'Mathlib.Topology.Homeomorph.Defs': (theorems: 131, definitions: 3),
    // 11 refused. 47 before 0.158.0.
    'Mathlib.Topology.Homotopy.Lifting': (theorems: 61, definitions: 4),
    'Mathlib.Topology.OpenPartialHomeomorph.Basic': (
      theorems: 48,
      definitions: 2,
    ),
    // 3 refused. 41 before 0.159.0.
    'Mathlib.Topology.OpenPartialHomeomorph.Constructions': (
      theorems: 43,
      definitions: 1,
    ),
    'Mathlib.Topology.OpenPartialHomeomorph.Defs': (
      theorems: 55,
      definitions: 3,
    ),
    // 1 refused. 70 before 0.159.0.
    'Mathlib.Topology.OpenPartialHomeomorph.IsImage': (
      theorems: 78,
      definitions: 3,
    ),
    // 4 refused.
    'Mathlib.Topology.VectorBundle.Hom': (theorems: 24, definitions: 0),
  });
}
