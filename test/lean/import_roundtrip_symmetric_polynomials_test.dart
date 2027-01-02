// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on symmetric polynomials,
/// ideals of polynomials, power series, divided powers, Nakayama's lemma,
/// rings of dimension zero, smooth maps and Witt vectors, added in 0.159.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Algebra.Polynomial.Eval.Degree': (theorems: 25, definitions: 0),
    // None refused.
    'Mathlib.Algebra.Polynomial.Lifts': (theorems: 23, definitions: 2),
    // 1 refused.
    'Mathlib.RingTheory.DividedPowers.Basic': (theorems: 34, definitions: 1),
    // 2 refused.
    'Mathlib.RingTheory.FractionalIdeal.Extended': (
      theorems: 24,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.RingTheory.Ideal.Pointwise': (theorems: 25, definitions: 0),
    // 1 refused.
    'Mathlib.RingTheory.KrullDimension.Zero': (theorems: 23, definitions: 0),
    // None refused.
    'Mathlib.RingTheory.MvPolynomial.Ideal': (theorems: 24, definitions: 0),
    // 1 refused.
    'Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem': (
      theorems: 23,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.RingTheory.MvPowerSeries.Expand': (theorems: 24, definitions: 1),
    // None refused.
    'Mathlib.RingTheory.MvPowerSeries.Inverse': (theorems: 23, definitions: 2),
    // None refused.
    'Mathlib.RingTheory.Nakayama': (theorems: 23, definitions: 0),
    // 5 refused.
    'Mathlib.RingTheory.RingHom.Smooth': (theorems: 18, definitions: 2),
    // None refused.
    'Mathlib.RingTheory.Spectrum.Maximal.Localization': (
      theorems: 23,
      definitions: 1,
    ),
    // 16 refused.
    'Mathlib.RingTheory.Teichmuller': (theorems: 7, definitions: 0),
    // None refused.
    'Mathlib.RingTheory.WittVector.Identities': (theorems: 25, definitions: 0),
  });
}
