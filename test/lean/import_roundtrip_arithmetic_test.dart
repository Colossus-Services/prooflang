// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on number theory, `p`-adic
/// numbers, polynomials, power and Laurent series and factorizations, added in
/// 0.150.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.CharP.Lemmas': (theorems: 51, definitions: 0),
    'Mathlib.Algebra.MvPolynomial.Degrees': (theorems: 86, definitions: 3),
    'Mathlib.Algebra.Order.Hom.Ring': (theorems: 64, definitions: 1),
    // 2 refused.
    'Mathlib.Algebra.Order.Ring.WithTop': (theorems: 49, definitions: 0),
    // 2 refused. 38 before 0.153.0.
    'Mathlib.Algebra.Polynomial.BigOperators': (theorems: 39, definitions: 0),
    'Mathlib.Algebra.Polynomial.Degree.Operations': (
      theorems: 138,
      definitions: 0,
    ),
    // 4 refused.
    'Mathlib.Algebra.Polynomial.Laurent': (theorems: 89, definitions: 4),
    // 8 refused. 81 before 0.159.0.
    'Mathlib.Algebra.QuadraticAlgebra.Basic': (theorems: 83, definitions: 2),
    // 7 refused.
    'Mathlib.Algebra.TrivSqZeroExt.Basic': (theorems: 120, definitions: 6),
    // 2 refused.
    'Mathlib.Basic.Sign.Defs': (theorems: 49, definitions: 3),
    'Mathlib.Data.Int.GCD': (theorems: 37, definitions: 3),
    'Mathlib.Data.NNRat.Defs': (theorems: 98, definitions: 2),
    // 1 refused.
    'Mathlib.Data.Nat.Factorization.Defs': (theorems: 42, definitions: 3),
    'Mathlib.Data.Nat.Factors': (theorems: 38, definitions: 0),
    'Mathlib.Data.Nat.Fib.Basic': (theorems: 34, definitions: 3),
    // None refused. 64 before 0.153.0.
    'Mathlib.Data.Rat.Cast.Order': (theorems: 65, definitions: 2),
    'Mathlib.FieldTheory.IntermediateField.Adjoin.Basic': (
      theorems: 89,
      definitions: 2,
    ),
    'Mathlib.NumberTheory.ArithmeticFunction.Misc': (
      theorems: 61,
      definitions: 1,
    ),
    // 3 refused.
    'Mathlib.NumberTheory.DirichletCharacter.Basic': (
      theorems: 70,
      definitions: 8,
    ),
    // 4 refused. 101 before 0.157.0.
    'Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic': (
      theorems: 107,
      definitions: 5,
    ),
    // 1 refused.
    'Mathlib.NumberTheory.Padics.PadicIntegers': (theorems: 84, definitions: 1),
    // 1 refused. 118 before 0.159.0.
    'Mathlib.NumberTheory.Padics.PadicNumbers': (theorems: 119, definitions: 5),
    // 16 refused.
    'Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion': (
      theorems: 52,
      definitions: 0,
    ),
    'Mathlib.RingTheory.DedekindDomain.Factorization': (
      theorems: 64,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.RingTheory.FreeCommRing': (theorems: 31, definitions: 7),
    // 4 refused.
    'Mathlib.RingTheory.HahnSeries.Multiplication': (
      theorems: 77,
      definitions: 2,
    ),
    // 2 refused.
    'Mathlib.RingTheory.PowerBasis': (theorems: 54, definitions: 1),
    // 1 refused.
    'Mathlib.RingTheory.PowerSeries.Substitution': (
      theorems: 83,
      definitions: 5,
    ),
    'Mathlib.RingTheory.Trace.Basic': (theorems: 47, definitions: 3),
  });
}
