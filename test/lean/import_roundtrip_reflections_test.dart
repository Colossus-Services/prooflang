// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on reflections, stochastic
/// and integer matrices, the Vandermonde determinant, rank and nullity, finitely
/// supported functions, double cosets, divisible hulls, orderings of a ring,
/// fields fixed by a group and perfect closures, added in 0.157.0.
void main() {
  roundTripSuite(const {
    // 6 refused.
    'Mathlib.Algebra.Algebra.Subalgebra.MulOpposite': (
      theorems: 34,
      definitions: 1,
    ),
    'Mathlib.Algebra.Field.Periodic': (theorems: 26, definitions: 0),
    'Mathlib.Algebra.Group.ForwardDiff': (theorems: 29, definitions: 2),
    'Mathlib.Algebra.Order.BigOperators.Group.List': (
      theorems: 60,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.Algebra.Order.Ring.Ordering.Defs': (theorems: 42, definitions: 0),
    'Mathlib.Algebra.Polynomial.Degree.SmallDegree': (
      theorems: 28,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.FieldTheory.Fixed': (theorems: 29, definitions: 0),
    'Mathlib.FieldTheory.PerfectClosure': (theorems: 24, definitions: 2),
    // 1 refused.
    'Mathlib.GroupTheory.DivisibleHull': (theorems: 27, definitions: 2),
    'Mathlib.GroupTheory.DoubleCoset': (theorems: 28, definitions: 3),
    'Mathlib.LinearAlgebra.AffineSpace.Dimension': (
      theorems: 29,
      definitions: 2,
    ),
    'Mathlib.LinearAlgebra.Dimension.RankNullity': (
      theorems: 30,
      definitions: 0,
    ),
    'Mathlib.LinearAlgebra.Finsupp.Defs': (theorems: 42, definitions: 0),
    // 2 refused.
    'Mathlib.LinearAlgebra.Finsupp.Supported': (theorems: 28, definitions: 0),
    'Mathlib.LinearAlgebra.Matrix.Ideal': (theorems: 33, definitions: 1),
    // 1 refused.
    'Mathlib.LinearAlgebra.Matrix.Integer': (theorems: 25, definitions: 2),
    'Mathlib.LinearAlgebra.Matrix.Stochastic': (theorems: 29, definitions: 0),
    'Mathlib.LinearAlgebra.Matrix.Vec': (theorems: 28, definitions: 1),
    'Mathlib.LinearAlgebra.Reflection': (theorems: 27, definitions: 0),
    'Mathlib.LinearAlgebra.TensorProduct.Defs': (theorems: 35, definitions: 1),
    'Mathlib.LinearAlgebra.Vandermonde': (theorems: 26, definitions: 3),
  });
}
