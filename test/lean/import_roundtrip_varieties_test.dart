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
    // 14 refused. 128 before 0.154.0, 129 before 0.155.0, without the points of
    // `Spec R` as the prime ideals of `R`, 146 before 0.158.0, 148 before 0.162.0.
    'Mathlib.AlgebraicGeometry.AffineScheme': (theorems: 153, definitions: 9),
    // 2 refused. 60 before 0.154.0, 62 before 0.158.0, 63 before 0.162.0.
    'Mathlib.AlgebraicGeometry.Birational.RationalMap': (
      theorems: 64,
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
    // 1 refused. 40 before 0.158.0.
    'Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties': (
      theorems: 42,
      definitions: 0,
    ),
    // 1 refused. 40 before 0.155.0, 50 before 0.158.0, 55 before 0.159.0, 56
    // before 0.162.0.
    'Mathlib.AlgebraicGeometry.ResidueField': (theorems: 58, definitions: 5),
    // 15 refused. 86 before 0.154.0, 92 before 0.155.0, 106 before 0.158.0, 131
    // before 0.159.0.
    'Mathlib.AlgebraicGeometry.Restrict': (theorems: 133, definitions: 2),
    // 18 refused. 34 before 0.154.0, 35 before 0.158.0.
    'Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat': (
      theorems: 38,
      definitions: 0,
    ),
    // 16 refused. 96 before 0.154.0, 104 before 0.155.0, 105 before 0.158.0, and
    // 4 definitions: what `SheafedSpace.IsOpenImmersion.invApp` names is now
    // declared, as another declaration mentions it.
    'Mathlib.Geometry.RingedSpace.OpenImmersion': (
      theorems: 121,
      definitions: 3,
    ),
    // 6 refused.
    'Mathlib.Topology.Category.Profinite.Nobeling.Basic': (
      theorems: 41,
      definitions: 13,
    ),
    // 10 refused. 55 before 0.158.0.
    'Mathlib.Topology.Category.TopCat.Opens': (theorems: 56, definitions: 3),
  });
}
