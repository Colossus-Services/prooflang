// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the mirror, the content
/// ideal and the integral normalization of a polynomial, Bernstein polynomials,
/// polynomials below a degree, derivatives of polynomials and power series in
/// several variables, characteristic polynomials of linear maps, and products in
/// lists and congruences, added in 0.160.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Algebra.BigOperators.Group.List.Lemmas': (
      theorems: 28,
      definitions: 0,
    ),
    // None refused. 21 before 0.162.0.
    'Mathlib.Algebra.MvPolynomial.PDeriv': (theorems: 22, definitions: 0),
    // None refused.
    'Mathlib.Algebra.Polynomial.Mirror': (theorems: 22, definitions: 1),
    // None refused.
    'Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap': (
      theorems: 22,
      definitions: 0,
    ),
    // 12 refused.
    'Mathlib.RingTheory.Congruence.BigOperators': (
      theorems: 10,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.RingTheory.MvPowerSeries.Derivative': (
      theorems: 16,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.RingTheory.Polynomial.Bernstein': (theorems: 22, definitions: 1),
    // None refused.
    'Mathlib.RingTheory.Polynomial.ContentIdeal': (
      theorems: 22,
      definitions: 1,
    ),
    // 2 refused.
    'Mathlib.RingTheory.Polynomial.DegreeLT': (theorems: 21, definitions: 2),
    // None refused.
    'Mathlib.RingTheory.Polynomial.IntegralNormalization': (
      theorems: 22,
      definitions: 1,
    ),
  });
}
