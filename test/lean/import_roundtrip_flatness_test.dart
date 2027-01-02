// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on flat and quasi-compact
/// morphisms, closed immersions, the normalization of a scheme, the structure
/// sheaf of a projective spectrum, addition on an elliptic curve, the projective
/// linear group and the homotopy category's triangles, added in 0.162.0.
void main() {
  roundTripSuite(const {
    // 2 refused.
    'Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated': (
      theorems: 41,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap': (
      theorems: 17,
      definitions: 3,
    ),
    // 6 refused.
    'Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion': (
      theorems: 27,
      definitions: 1,
    ),
    // 2 refused.
    'Mathlib.AlgebraicGeometry.Morphisms.Flat': (theorems: 23, definitions: 0),
    // 4 refused.
    'Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact': (
      theorems: 22,
      definitions: 0,
    ),
    // 11 refused.
    'Mathlib.AlgebraicGeometry.Normalization': (theorems: 26, definitions: 0),
    // 11 refused.
    'Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf': (
      theorems: 11,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective': (
      theorems: 21,
      definitions: 1,
    ),
  });
}
