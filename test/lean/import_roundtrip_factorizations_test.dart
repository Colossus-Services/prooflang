// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on Euler products, sums and
/// continuations of L-series, the Eisenstein series of weight two, quadratic
/// characters, units of number fields and of integers modulo `n`, inverses of
/// fractional ideals, orders of vanishing, evaluation of power series and the
/// ring of factorizations of a polynomial, added in 0.157.0.
void main() {
  roundTripSuite(const {
    'Mathlib.NumberTheory.ArithmeticFunction.Zeta': (
      theorems: 28,
      definitions: 0,
    ),
    'Mathlib.NumberTheory.EulerProduct.Basic': (theorems: 28, definitions: 0),
    'Mathlib.NumberTheory.Height.MvPolynomial': (theorems: 24, definitions: 1),
    'Mathlib.NumberTheory.LSeries.DirichletContinuation': (
      theorems: 26,
      definitions: 4,
    ),
    'Mathlib.NumberTheory.LSeries.Linearity': (theorems: 28, definitions: 0),
    // 1 refused.
    'Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic': (
      theorems: 26,
      definitions: 1,
    ),
    'Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable': (
      theorems: 19,
      definitions: 0,
    ),
    'Mathlib.NumberTheory.NumberField.Units.Basic': (
      theorems: 27,
      definitions: 2,
    ),
    // 1 refused.
    'Mathlib.RingTheory.Extension.Presentation.Core': (
      theorems: 34,
      definitions: 5,
    ),
    'Mathlib.RingTheory.FractionalIdeal.Inverse': (
      theorems: 33,
      definitions: 0,
    ),
    'Mathlib.RingTheory.MatrixAlgebra': (theorems: 29, definitions: 3),
    'Mathlib.RingTheory.OrderOfVanishing.Basic': (theorems: 28, definitions: 2),
    // 6 refused.
    'Mathlib.RingTheory.Polynomial.UniversalFactorizationRing': (
      theorems: 31,
      definitions: 0,
    ),
    'Mathlib.RingTheory.PowerSeries.Evaluation': (theorems: 29, definitions: 1),
    // 1 refused.
    'Mathlib.RingTheory.ZMod.UnitsCyclic': (theorems: 27, definitions: 0),
  });
}
