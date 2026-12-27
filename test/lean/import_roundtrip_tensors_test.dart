// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on tensor products, direct
/// sums, torsion, flat, simple and Artinian modules, the division and
/// derivative of polynomials, Galois and purely inseparable extensions, the
/// inverse of a matrix and finite dimension, added in 0.147.0.
void main() {
  roundTripSuite(const {
    // None refused, but for the modules that say otherwise.
    // 2 refused.
    'Mathlib.RingTheory.TensorProduct.Maps': (theorems: 99, definitions: 0),
    // 2 refused.
    'Mathlib.LinearAlgebra.TensorProduct.Tower': (
      theorems: 113,
      definitions: 2,
    ),
    // 11 refused, most as a `DirectSum` is read as the `DFinsupp` it is.
    'Mathlib.Algebra.DirectSum.Module': (theorems: 65, definitions: 6),
    // 5 refused.
    'Mathlib.LinearAlgebra.DFinsupp': (theorems: 59, definitions: 0),
    'Mathlib.LinearAlgebra.Finsupp.LinearCombination': (
      theorems: 59,
      definitions: 0,
    ),
    'Mathlib.Algebra.Module.Torsion.Basic': (theorems: 97, definitions: 2),
    // 1 refused.
    'Mathlib.RingTheory.Flat.Basic': (theorems: 61, definitions: 0),
    // 2 refused.
    'Mathlib.RingTheory.SimpleModule.Basic': (theorems: 65, definitions: 0),
    'Mathlib.RingTheory.Artinian.Module': (theorems: 81, definitions: 0),
    'Mathlib.Algebra.Polynomial.Derivative': (theorems: 105, definitions: 0),
    'Mathlib.Algebra.Polynomial.FieldDivision': (theorems: 107, definitions: 2),
    'Mathlib.RingTheory.Polynomial.Basic': (theorems: 72, definitions: 5),
    // 1 refused.
    'Mathlib.Algebra.MvPolynomial.Equiv': (theorems: 112, definitions: 8),
    'Mathlib.Algebra.MonoidAlgebra.Basic': (theorems: 143, definitions: 4),
    'Mathlib.FieldTheory.PurelyInseparable.Basic': (
      theorems: 62,
      definitions: 0,
    ),
    // 3 refused.
    'Mathlib.FieldTheory.Galois.Basic': (theorems: 73, definitions: 0),
    // 1 refused.
    'Mathlib.LinearAlgebra.Matrix.Notation': (theorems: 64, definitions: 1),
    'Mathlib.LinearAlgebra.Matrix.NonsingularInverse': (
      theorems: 105,
      definitions: 3,
    ),
    'Mathlib.LinearAlgebra.Dimension.StrongRankCondition': (
      theorems: 62,
      definitions: 0,
    ),
    'Mathlib.LinearAlgebra.Dimension.Finite': (theorems: 62, definitions: 1),
  });
}
