// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on affine maps, matrices
/// (adjugates, Hadamard products, Hermitian and invertible ones), quadratic
/// forms and semisimple endomorphisms, added in 0.151.0.
void main() {
  roundTripSuite(const {
    'Mathlib.LinearAlgebra.AffineSpace.AffineMap': (
      theorems: 136,
      definitions: 0,
    ),
    'Mathlib.LinearAlgebra.FiniteDimensional.Basic': (
      theorems: 62,
      definitions: 1,
    ),
    'Mathlib.LinearAlgebra.Finsupp.LSum': (theorems: 35, definitions: 1),
    'Mathlib.LinearAlgebra.Matrix.Adjugate': (theorems: 52, definitions: 3),
    'Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs': (
      theorems: 77,
      definitions: 10,
    ),
    'Mathlib.LinearAlgebra.Matrix.Hadamard': (theorems: 32, definitions: 1),
    'Mathlib.LinearAlgebra.Matrix.Hermitian': (theorems: 63, definitions: 1),
    // 1 refused.
    'Mathlib.LinearAlgebra.Multilinear.Curry': (theorems: 33, definitions: 0),
    // 2 refused.
    'Mathlib.LinearAlgebra.QuadraticForm.Prod': (theorems: 39, definitions: 2),
    'Mathlib.LinearAlgebra.SModEq.Basic': (theorems: 30, definitions: 1),
    // 4 refused.
    'Mathlib.LinearAlgebra.Semisimple': (theorems: 24, definitions: 0),
  });
}
