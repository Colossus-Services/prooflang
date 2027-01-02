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
    // 2 refused. 147 before 0.154.0.
    'Mathlib.Algebra.Homology.ShortComplex.Preadditive': (
      theorems: 155,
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
    // 19 refused. 34 before 0.154.0, 36 before 0.155.0, 42 before 0.158.0.
    'Mathlib.AlgebraicGeometry.GammaSpecAdjunction': (
      theorems: 51,
      definitions: 4,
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
    // 1 refused. 25 before 0.157.0.
    'Mathlib.CategoryTheory.GradedObject': (theorems: 64, definitions: 7),
    'Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks': (
      theorems: 64,
      definitions: 12,
    ),
    // 14 refused. 82 before 0.154.0, 86 before 0.157.0.
    'Mathlib.CategoryTheory.Monoidal.Cartesian.Mon': (
      theorems: 96,
      definitions: 0,
    ),
    // 17 refused. 23 before 0.160.0.
    'Mathlib.CategoryTheory.Monoidal.DayConvolution': (
      theorems: 51,
      definitions: 1,
    ),
    'Mathlib.CategoryTheory.ObjectProperty.Basic': (
      theorems: 30,
      definitions: 4,
    ),
    // 11 refused. 17 before 0.154.0.
    'Mathlib.CategoryTheory.Sites.Subcanonical': (theorems: 22, definitions: 1),
    // 16 refused. 15 before 0.158.0.
    'Mathlib.CategoryTheory.Sums.Basic': (theorems: 25, definitions: 6),
    // None refused. 85 before 0.154.0.
    'Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE': (
      theorems: 97,
      definitions: 6,
    ),
    // None refused. 19 before 0.157.0.
    'Mathlib.Topology.Category.TopCat.Monoidal': (theorems: 39, definitions: 2),
  });
}
