// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on truncations of
/// triangulated categories, mapping cones, injective and projective dimension,
/// graded objects, Day convolution, sums of categories, Weierstrass curves and
/// the adjunction of `Γ` and `Spec`, added in 0.153.0.
void main() {
  roundTripSuite(const {
    // 6 refused.
    'Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift': (
      theorems: 70,
      definitions: 0,
    ),
    // 2 refused.
    'Mathlib.Algebra.Homology.HomotopyCategory.MappingCone': (
      theorems: 79,
      definitions: 0,
    ),
    // 10 refused.
    'Mathlib.Algebra.Homology.ShortComplex.Preadditive': (
      theorems: 147,
      definitions: 4,
    ),
    'Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange': (
      theorems: 35,
      definitions: 1,
    ),
    'Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass': (
      theorems: 71,
      definitions: 12,
    ),
    // 39 refused.
    'Mathlib.AlgebraicGeometry.GammaSpecAdjunction': (
      theorems: 34,
      definitions: 2,
    ),
    'Mathlib.AlgebraicGeometry.IdealSheaf.Functorial': (
      theorems: 34,
      definitions: 1,
    ),
    'Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations': (
      theorems: 34,
      definitions: 5,
    ),
    'Mathlib.CategoryTheory.Abelian.Injective.Dimension': (
      theorems: 33,
      definitions: 1,
    ),
    'Mathlib.CategoryTheory.Abelian.Projective.Dimension': (
      theorems: 33,
      definitions: 1,
    ),
    // 40 refused.
    'Mathlib.CategoryTheory.GradedObject': (theorems: 25, definitions: 7),
    'Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks': (
      theorems: 64,
      definitions: 8,
    ),
    // 30 refused.
    'Mathlib.CategoryTheory.Monoidal.Cartesian.Mon': (
      theorems: 82,
      definitions: 0,
    ),
    // 45 refused.
    'Mathlib.CategoryTheory.Monoidal.DayConvolution': (
      theorems: 23,
      definitions: 1,
    ),
    'Mathlib.CategoryTheory.ObjectProperty.Basic': (
      theorems: 30,
      definitions: 4,
    ),
    // 17 refused.
    'Mathlib.CategoryTheory.Sites.Subcanonical': (theorems: 17, definitions: 1),
    // 26 refused.
    'Mathlib.CategoryTheory.Sums.Basic': (theorems: 15, definitions: 6),
    // 12 refused.
    'Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE': (
      theorems: 85,
      definitions: 6,
    ),
    // 20 refused.
    'Mathlib.Topology.Category.TopCat.Monoidal': (theorems: 19, definitions: 2),
  });
}
