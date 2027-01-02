// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on polynomials and power
/// series in several variables, valuations, localization, tensor products,
/// quadratic forms, affine subspaces and free groups, added in 0.146.0.
void main() {
  roundTripSuite(const {
    // None refused, but for the modules that say otherwise.
    // 2 refused. 176 before 0.162.0.
    'Mathlib.Algebra.MvPolynomial.Basic': (theorems: 178, definitions: 5),
    // None refused. 132 before 0.162.0.
    'Mathlib.Algebra.MvPolynomial.Eval': (theorems: 133, definitions: 5),
    'Mathlib.RingTheory.MvPowerSeries.Basic': (theorems: 113, definitions: 8),
    // 3 refused.
    'Mathlib.RingTheory.Valuation.Basic': (theorems: 203, definitions: 8),
    'Mathlib.RingTheory.Multiplicity': (theorems: 139, definitions: 4),
    // 7 refused. 121 before 0.157.0, 122 before 0.162.0.
    'Mathlib.RingTheory.Localization.Defs': (theorems: 124, definitions: 2),
    // 19 refused, most of them on a quotient of a quotient ring
    // (`quotEquivQuotMap_apply`). 107 before 0.148.0, 109 before 0.158.0, 110
    // before 0.162.0.
    'Mathlib.RingTheory.AdjoinRoot': (theorems: 111, definitions: 3),
    // 2 refused.
    'Mathlib.RingTheory.Spectrum.Prime.Topology': (
      theorems: 143,
      definitions: 2,
    ),
    'Mathlib.Algebra.BigOperators.Finprod': (theorems: 290, definitions: 2),
    // 4 refused.
    'Mathlib.Algebra.Order.Monoid.Unbundled.WithTop': (
      theorems: 197,
      definitions: 7,
    ),
    'Mathlib.LinearAlgebra.TensorProduct.Map': (theorems: 125, definitions: 2),
    // 1 refused. A `BilinMap` is seen as the linear map it abbreviates.
    'Mathlib.LinearAlgebra.QuadraticForm.Basic': (
      theorems: 159,
      definitions: 13,
    ),
    // 2 refused. 132 before 0.148.0, 133 before 0.159.0.
    'Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic': (
      theorems: 136,
      definitions: 1,
    ),
    // 1 refused. 116 before 0.152.0.
    'Mathlib.LinearAlgebra.Matrix.Defs': (theorems: 120, definitions: 20),
    // 1 refused.
    'Mathlib.GroupTheory.FreeGroup.Basic': (theorems: 232, definitions: 15),
  });
}
