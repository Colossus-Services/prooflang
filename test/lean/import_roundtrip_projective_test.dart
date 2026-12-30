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
  // `Modules.Sheaf` takes 15 minutes or more on CI, beside other modules, and
  // under 3 alone on a faster machine (0.155.0): its import checks a source of
  // two megabytes some sixty times.
  roundTripSuite(
    minutes: const {'Mathlib.AlgebraicGeometry.Modules.Sheaf': 25},
    const {
      // 4 refused.
      'Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle': (
        theorems: 52,
        definitions: 0,
      ),
      // None refused. 186 before 0.155.0.
      'Mathlib.Algebra.Homology.ShortComplex.LeftHomology': (
        theorems: 204,
        definitions: 22,
      ),
      // 10 refused. 209 before 0.155.0, without what the data of the opposite
      // complex is made of.
      'Mathlib.Algebra.Homology.ShortComplex.RightHomology': (
        theorems: 249,
        definitions: 28,
      ),
      // 20 refused. 115 before 0.155.0.
      'Mathlib.Algebra.Homology.SpectralObject.Page': (
        theorems: 131,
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
      // 5 refused. 101 before 0.155.0.
      'Mathlib.AlgebraicGeometry.IdealSheaf.Basic': (
        theorems: 102,
        definitions: 4,
      ),
      // 35 refused.
      'Mathlib.AlgebraicGeometry.Modules.Sheaf': (theorems: 40, definitions: 4),
      // 21 refused. 98 before 0.155.0.
      'Mathlib.AlgebraicGeometry.OpenImmersion': (
        theorems: 102,
        definitions: 5,
      ),
      // 1 refused.
      'Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology': (
        theorems: 68,
        definitions: 3,
      ),
      // 60 refused. 47 before 0.155.0.
      'Mathlib.AlgebraicGeometry.Pullbacks': (theorems: 48, definitions: 0),
      // 18 refused. 28 before 0.155.0.
      'Mathlib.AlgebraicGeometry.StructureSheaf': (
        theorems: 34,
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
        definitions: 11,
      ),
    },
  );
}
