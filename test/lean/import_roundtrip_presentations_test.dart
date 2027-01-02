// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on exact sequences,
/// presentations of modules, finitely generated groups, complements of
/// subgroups, permutations' signs, bases, block and definite matrices, and
/// tensor products of families, added in 0.148.0.
void main() {
  roundTripSuite(const {
    // 2 refused.
    'Mathlib.Algebra.Exact.Basic': (theorems: 67, definitions: 2),
    // 1 refused.
    'Mathlib.Algebra.Lie.OfAssociative': (theorems: 41, definitions: 1),
    // None refused. 35 before 0.162.0.
    'Mathlib.Algebra.Module.FinitePresentation': (theorems: 36, definitions: 0),
    // 5 refused. 69 before 0.152.0.
    'Mathlib.Algebra.Module.Presentation.Basic': (theorems: 72, definitions: 3),
    'Mathlib.Algebra.Module.Torsion.Free': (theorems: 37, definitions: 0),
    'Mathlib.Algebra.MvPolynomial.CommRing': (theorems: 25, definitions: 0),
    // 1 refused.
    'Mathlib.FieldTheory.IsAlgClosed.Basic': (theorems: 53, definitions: 1),
    // None refused. 155 before 0.158.0.
    'Mathlib.GroupTheory.Complement': (theorems: 157, definitions: 5),
    // None refused. 168 before 0.162.0.
    'Mathlib.GroupTheory.Finiteness': (theorems: 172, definitions: 0),
    'Mathlib.GroupTheory.GroupAction.SubMulAction': (
      theorems: 102,
      definitions: 2,
    ),
    'Mathlib.GroupTheory.Perm.Sign': (theorems: 50, definitions: 3),
    'Mathlib.LinearAlgebra.Basis.Basic': (theorems: 32, definitions: 1),
    'Mathlib.LinearAlgebra.DirectSum.Finsupp': (theorems: 36, definitions: 1),
    'Mathlib.LinearAlgebra.Matrix.Block': (theorems: 52, definitions: 1),
    // 1 refused.
    'Mathlib.LinearAlgebra.Matrix.PosDef': (theorems: 93, definitions: 3),
    // 74 before 0.150.0.
    'Mathlib.LinearAlgebra.PiTensorProduct.Basic': (
      theorems: 76,
      definitions: 4,
    ),
    'Mathlib.LinearAlgebra.SesquilinearForm.Basic': (
      theorems: 89,
      definitions: 3,
    ),
    'Mathlib.LinearAlgebra.TensorProduct.RightExactness': (
      theorems: 30,
      definitions: 0,
    ),
  });
}
