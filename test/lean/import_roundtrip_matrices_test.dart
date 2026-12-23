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
    // 11 refused: `+`, `-` and `0` beside another instance (5), and 6 that
    // read back with another meaning. 119 before 0.137.0, without linear and
    // algebra equivalences.
    'Mathlib.Data.Matrix.Basic': (theorems: 146, definitions: 2),
    // 16 refused: arithmetic beside another instance, and a numeral that is
    // a variable.
    'Mathlib.Data.Matrix.Mul': (theorems: 177, definitions: 3),
    // 5 refused: the expansions along a row or a column, at `Fin(n + 1)`.
    'Mathlib.LinearAlgebra.Matrix.Determinant.Basic': (
      theorems: 85,
      definitions: 0,
    ),
    // 11 refused, among them products over a list's elements by index.
    'Mathlib.Algebra.BigOperators.Fin': (theorems: 152, definitions: 2),
    // 4 refused: a quotient's representative (3), and a `0`.
    'Mathlib.Algebra.GroupWithZero.Associated': (theorems: 117, definitions: 1),
    // 13 refused: `*` and `+` beside another instance, the structure's own.
    'Mathlib.Algebra.Ring.Equiv': (theorems: 154, definitions: 3),
    // 5 refused: `Nat.divisors` itself, which the prelude provides, a numeral
    // that is a variable, and 3 that read back with another meaning.
    'Mathlib.NumberTheory.Divisors': (theorems: 121, definitions: 3),
    // None refused.
    'Mathlib.Data.Nat.Factorization.Basic': (theorems: 82, definitions: 0),
  });
}
