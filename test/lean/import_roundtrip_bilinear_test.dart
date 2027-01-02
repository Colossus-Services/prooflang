// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on bilinear and
/// sesquilinear forms, Clifford and exterior algebras, root systems and
/// matrices, added in 0.152.0.
void main() {
  roundTripSuite(const {
    'Mathlib.LinearAlgebra.BilinearForm.Hom': (theorems: 34, definitions: 2),
    'Mathlib.LinearAlgebra.BilinearForm.Properties': (
      theorems: 69,
      definitions: 3,
    ),
    // None refused. 35 before 0.159.0.
    'Mathlib.LinearAlgebra.CliffordAlgebra.Basic': (
      theorems: 36,
      definitions: 0,
    ),
    'Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation': (
      theorems: 43,
      definitions: 0,
    ),
    'Mathlib.LinearAlgebra.Dual.Defs': (theorems: 63, definitions: 1),
    // None refused. 52 before 0.159.0.
    'Mathlib.LinearAlgebra.ExteriorAlgebra.Basic': (
      theorems: 53,
      definitions: 0,
    ),
    // 10 refused.
    'Mathlib.LinearAlgebra.ExteriorPower.Basic': (theorems: 47, definitions: 1),
    'Mathlib.LinearAlgebra.Matrix.Charpoly.Basic': (
      theorems: 44,
      definitions: 2,
    ),
    'Mathlib.LinearAlgebra.Matrix.ConjTranspose': (
      theorems: 78,
      definitions: 1,
    ),
    'Mathlib.LinearAlgebra.Matrix.Reindex': (theorems: 46, definitions: 0),
    'Mathlib.LinearAlgebra.Matrix.SemiringInverse': (
      theorems: 55,
      definitions: 4,
    ),
    'Mathlib.LinearAlgebra.Matrix.SesquilinearForm': (
      theorems: 96,
      definitions: 7,
    ),
    // 1 refused.
    'Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup': (
      theorems: 106,
      definitions: 4,
    ),
    'Mathlib.LinearAlgebra.Ray': (theorems: 83, definitions: 4),
    // 1 refused.
    'Mathlib.LinearAlgebra.RootSystem.Base': (theorems: 64, definitions: 2),
    'Mathlib.LinearAlgebra.RootSystem.IsValuedIn': (
      theorems: 44,
      definitions: 2,
    ),
    'Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal': (
      theorems: 40,
      definitions: 0,
    ),
    'Mathlib.LinearAlgebra.TensorProduct.Associator': (
      theorems: 44,
      definitions: 0,
    ),
    'Mathlib.LinearAlgebra.Transvection.Basic': (theorems: 52, definitions: 0),
  });
}
