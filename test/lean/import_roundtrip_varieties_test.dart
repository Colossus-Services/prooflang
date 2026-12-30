// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on affine schemes, their
/// open parts, residue fields and rational maps, affine elliptic curves, open
/// immersions and categories of spaces, added in 0.152.0.
void main() {
  roundTripSuite(const {
    // 41 refused. 128 before 0.154.0.
    'Mathlib.AlgebraicGeometry.AffineScheme': (theorems: 129, definitions: 7),
    // 4 refused. 60 before 0.154.0.
    'Mathlib.AlgebraicGeometry.Birational.RationalMap': (
      theorems: 62,
      definitions: 6,
    ),
    'Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic': (
      theorems: 40,
      definitions: 5,
    ),
    'Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula': (
      theorems: 47,
      definitions: 8,
    ),
    // 3 refused.
    'Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties': (
      theorems: 40,
      definitions: 0,
    ),
    // 24 refused.
    'Mathlib.AlgebraicGeometry.ResidueField': (theorems: 40, definitions: 4),
    // 62 refused. 86 before 0.154.0.
    'Mathlib.AlgebraicGeometry.Restrict': (theorems: 92, definitions: 2),
    // 21 refused. 34 before 0.154.0.
    'Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat': (
      theorems: 35,
      definitions: 1,
    ),
    // 33 refused. 96 before 0.154.0.
    'Mathlib.Geometry.RingedSpace.OpenImmersion': (
      theorems: 104,
      definitions: 4,
    ),
    // 6 refused.
    'Mathlib.Topology.Category.Profinite.Nobeling.Basic': (
      theorems: 41,
      definitions: 13,
    ),
    // 11 refused.
    'Mathlib.Topology.Category.TopCat.Opens': (theorems: 55, definitions: 2),
  });
}
