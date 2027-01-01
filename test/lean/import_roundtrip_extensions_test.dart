// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on extensions of rings:
/// localizations, integral, smooth and quasi-finite algebras, differentials,
/// transcendence bases, monomial orders and valuations, added in 0.151.0.
void main() {
  roundTripSuite(const {
    'Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis': (
      theorems: 55,
      definitions: 0,
    ),
    'Mathlib.RingTheory.Binomial': (theorems: 52, definitions: 2),
    // 2 refused.
    'Mathlib.RingTheory.Congruence.Defs': (theorems: 43, definitions: 1),
    'Mathlib.RingTheory.Extension.Presentation.Submersive': (
      theorems: 51,
      definitions: 2,
    ),
    'Mathlib.RingTheory.Ideal.KrullsHeightTheorem': (
      theorems: 34,
      definitions: 0,
    ),
    'Mathlib.RingTheory.IntegralClosure.Algebra.Basic': (
      theorems: 37,
      definitions: 0,
    ),
    'Mathlib.RingTheory.Invariant.Basic': (theorems: 25, definitions: 1),
    // 10 refused.
    'Mathlib.RingTheory.Kaehler.Basic': (theorems: 51, definitions: 2),
    // 13 refused. 42 before 0.157.0.
    'Mathlib.RingTheory.Localization.Basic': (theorems: 45, definitions: 1),
    // 3 refused.
    'Mathlib.RingTheory.Localization.Integral': (theorems: 28, definitions: 0),
    // 1 refused.
    'Mathlib.RingTheory.MvPolynomial.MonomialOrder': (
      theorems: 177,
      definitions: 4,
    ),
    'Mathlib.RingTheory.PowerSeries.Order': (theorems: 56, definitions: 2),
    'Mathlib.RingTheory.PowerSeries.Trunc': (theorems: 31, definitions: 0),
    'Mathlib.RingTheory.QuasiFinite.Basic': (theorems: 34, definitions: 0),
    // 7 refused.
    'Mathlib.RingTheory.Smooth.Basic': (theorems: 31, definitions: 0),
    // 1 refused.
    'Mathlib.RingTheory.TwoSidedIdeal.Operations': (
      theorems: 35,
      definitions: 1,
    ),
    'Mathlib.RingTheory.UniqueFactorizationDomain.Basic': (
      theorems: 36,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.RingTheory.Valuation.ValuativeRel.Basic': (
      theorems: 174,
      definitions: 4,
    ),
  });
}
