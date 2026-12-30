// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on projective and Jacobian
/// coordinates of elliptic curves, pullbacks and open immersions of schemes,
/// structure sheaves, the homology data of short complexes, spectral objects,
/// biproducts, images and the diagrams of pullbacks, added in 0.154.0.
void main() {
  // `Modules.Sheaf` takes about 15 minutes on CI: its import starts over three
  // times, each with more of its definitions as externs, and settles again every
  // unfolding it had settled.
  roundTripSuite(
    minutes: const {'Mathlib.AlgebraicGeometry.Modules.Sheaf': 25},
    const {
      // 4 refused.
      'Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle': (
        theorems: 52,
        definitions: 0,
      ),
      // 18 refused.
      'Mathlib.Algebra.Homology.ShortComplex.LeftHomology': (
        theorems: 186,
        definitions: 21,
      ),
      // 50 refused.
      'Mathlib.Algebra.Homology.ShortComplex.RightHomology': (
        theorems: 209,
        definitions: 23,
      ),
      // 36 refused.
      'Mathlib.Algebra.Homology.SpectralObject.Page': (
        theorems: 115,
        definitions: 3,
      ),
      'Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic': (
        theorems: 84,
        definitions: 11,
      ),
      // 5 refused.
      'Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic': (
        theorems: 68,
        definitions: 6,
      ),
      'Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Formula': (
        theorems: 115,
        definitions: 13,
      ),
      'Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms': (
        theorems: 119,
        definitions: 6,
      ),
      // 5 refused.
      'Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic': (
        theorems: 67,
        definitions: 6,
      ),
      'Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Formula': (
        theorems: 121,
        definitions: 13,
      ),
      // 6 refused.
      'Mathlib.AlgebraicGeometry.IdealSheaf.Basic': (
        theorems: 101,
        definitions: 4,
      ),
      // 37 refused.
      'Mathlib.AlgebraicGeometry.Modules.Sheaf': (theorems: 40, definitions: 3),
      // 26 refused.
      'Mathlib.AlgebraicGeometry.OpenImmersion': (theorems: 98, definitions: 3),
      // 1 refused.
      'Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology': (
        theorems: 68,
        definitions: 3,
      ),
      // 62 refused.
      'Mathlib.AlgebraicGeometry.Pullbacks': (theorems: 47, definitions: 0),
      // 24 refused.
      'Mathlib.AlgebraicGeometry.StructureSheaf': (
        theorems: 28,
        definitions: 1,
      ),
      // 6 refused.
      'Mathlib.CategoryTheory.Limits.Shapes.Biproducts': (
        theorems: 162,
        definitions: 10,
      ),
      // 1 refused.
      'Mathlib.CategoryTheory.Limits.Shapes.Images': (
        theorems: 138,
        definitions: 12,
      ),
      'Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan': (
        theorems: 58,
        definitions: 0,
      ),
      // 5 refused.
      'Mathlib.CategoryTheory.MorphismProperty.Representable': (
        theorems: 72,
        definitions: 10,
      ),
    },
  );
}
