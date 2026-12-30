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
    // 21 refused. 128 before 0.154.0, 129 before 0.155.0, without the points of
    // `Spec R` as the prime ideals of `R`.
    'Mathlib.AlgebraicGeometry.AffineScheme': (theorems: 146, definitions: 9),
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
    // 9 refused. 40 before 0.155.0.
    'Mathlib.AlgebraicGeometry.ResidueField': (theorems: 50, definitions: 4),
    // 42 refused. 86 before 0.154.0, 92 before 0.155.0.
    'Mathlib.AlgebraicGeometry.Restrict': (theorems: 106, definitions: 2),
    // 21 refused. 34 before 0.154.0.
    'Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat': (
      theorems: 35,
      definitions: 0,
    ),
    // 32 refused. 96 before 0.154.0, 104 before 0.155.0.
    'Mathlib.Geometry.RingedSpace.OpenImmersion': (
      theorems: 105,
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
