// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on localizations at a
/// prime, algebraic and integrally closed extensions, class groups, discrete
/// valuation rings, graded algebras, number fields and L-series, added in
/// 0.148.0.
void main() {
  roundTripSuite(const {
    // 7 refused. 28 before 0.152.0.
    'Mathlib.RingTheory.AdicCompletion.Algebra': (theorems: 32, definitions: 1),
    'Mathlib.RingTheory.Algebraic.Basic': (theorems: 94, definitions: 0),
    // 3 refused.
    'Mathlib.RingTheory.ClassGroup.Basic': (theorems: 31, definitions: 1),
    'Mathlib.RingTheory.Coprime.Lemmas': (theorems: 41, definitions: 0),
    'Mathlib.RingTheory.DiscreteValuationRing.Basic': (
      theorems: 58,
      definitions: 2,
    ),
    // None refused. 50 before 0.162.0.
    'Mathlib.RingTheory.FiniteType': (theorems: 52, definitions: 2),
    'Mathlib.RingTheory.Flat.FaithfullyFlat.Basic': (
      theorems: 47,
      definitions: 0,
    ),
    'Mathlib.RingTheory.GradedAlgebra.Basic': (theorems: 31, definitions: 1),
    'Mathlib.RingTheory.IntegralClosure.IntegrallyClosed': (
      theorems: 33,
      definitions: 0,
    ),
    // 13 refused.
    'Mathlib.RingTheory.Localization.AtPrime.Basic': (
      theorems: 47,
      definitions: 0,
    ),
    'Mathlib.RingTheory.Localization.BaseChange': (
      theorems: 32,
      definitions: 0,
    ),
    // 2 refused, at an instance of a class by its abbreviation
    // (`GradedAlgebra`) that Mathlib registers only in this file.
    'Mathlib.RingTheory.MvPolynomial.Homogeneous': (
      theorems: 74,
      definitions: 2,
    ),
    'Mathlib.NumberTheory.LSeries.Basic': (theorems: 39, definitions: 5),
    'Mathlib.NumberTheory.NumberField.Basic': (theorems: 43, definitions: 4),
  });
}
