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
    // 8 refused: `0` applied as a function (2), and 6 that read back with
    // another meaning. 119 before 0.137.0, without linear and algebra
    // equivalences.
    'Mathlib.Data.Matrix.Basic': (theorems: 149, definitions: 2),
    // 10 refused: 7 that read back with another meaning, a numeral that is a
    // variable (2), and a product applied as a function.
    'Mathlib.Data.Matrix.Mul': (theorems: 183, definitions: 4),
    // 5 refused: the expansions along a row or a column, at `Fin(n + 1)`.
    'Mathlib.LinearAlgebra.Matrix.Determinant.Basic': (
      theorems: 85,
      definitions: 0,
    ),
    // 11 refused, among them products over a list's elements by index.
    'Mathlib.Algebra.BigOperators.Fin': (theorems: 152, definitions: 2),
    // 3 refused: a quotient's representative.
    'Mathlib.Algebra.GroupWithZero.Associated': (theorems: 118, definitions: 1),
    // 1 refused: `RingEquiv.symm_mk`. 154 before 0.139.0, without `*` and `+`
    // beside another instance.
    'Mathlib.Algebra.Ring.Equiv': (theorems: 164, definitions: 3),
    // 5 refused: `Nat.divisors` itself, which the prelude provides, a numeral
    // that is a variable, and 3 that read back with another meaning.
    'Mathlib.NumberTheory.Divisors': (theorems: 121, definitions: 3),
    // None refused.
    'Mathlib.Data.Nat.Factorization.Basic': (theorems: 82, definitions: 0),
  });
}
