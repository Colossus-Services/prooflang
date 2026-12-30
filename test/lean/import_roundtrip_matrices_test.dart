// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on matrices and
/// determinants, on products over `Fin(n)`, on ring isomorphisms and on
/// divisors, added in 0.136.0.
void main() {
  roundTripSuite(const {
    // None refused. 119 before 0.137.0, without linear and algebra
    // equivalences; 149 before 0.140.0; 155 before 0.152.0, without `0` applied
    // as a function.
    'Mathlib.Data.Matrix.Basic': (theorems: 157, definitions: 2),
    // None refused. 183 before 0.140.0, without hidden arguments by name and a
    // numeral that is a variable; 192 before 0.152.0, without a product applied
    // as a function.
    'Mathlib.Data.Matrix.Mul': (theorems: 193, definitions: 7),
    // None refused. 85 before 0.147.0, without the expansions along a row or a
    // column, at `Fin(n + 1)`.
    'Mathlib.LinearAlgebra.Matrix.Determinant.Basic': (
      theorems: 90,
      definitions: 2,
    ),
    // None refused. 158 before 0.147.0, without those about `Fin.cons` and
    // `Fin.snoc`; 162 before 0.148.0.
    'Mathlib.Algebra.BigOperators.Fin': (theorems: 163, definitions: 2),
    // None refused.
    'Mathlib.Algebra.GroupWithZero.Associated': (theorems: 121, definitions: 1),
    // 1 refused: `RingEquiv.symm_mk`. 154 before 0.139.0, without `*` and `+`
    // beside another instance.
    'Mathlib.Algebra.Ring.Equiv': (theorems: 164, definitions: 3),
    // 1 refused: `Nat.divisors` itself, which the prelude provides.
    'Mathlib.NumberTheory.Divisors': (theorems: 125, definitions: 3),
    // None refused.
    'Mathlib.Data.Nat.Factorization.Basic': (theorems: 82, definitions: 0),
  });
}
