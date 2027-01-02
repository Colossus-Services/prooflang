// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on valuation subrings,
/// Dedekind domains, completions, integral and nilpotent elements, roots of
/// unity, derivations, coalgebras and tensor products of rings, added in
/// 0.149.0.
void main() {
  roundTripSuite(const {
    // 10 refused. 83 before 0.152.0.
    'Mathlib.RingTheory.AdicCompletion.Basic': (theorems: 92, definitions: 0),
    'Mathlib.RingTheory.Algebraic.Integral': (theorems: 69, definitions: 0),
    // 1 refused.
    'Mathlib.RingTheory.Coalgebra.Basic': (theorems: 57, definitions: 0),
    // 1 refused.
    'Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation': (
      theorems: 62,
      definitions: 1,
    ),
    // None refused. 98 before 0.151.0, 100 before 0.157.0, 102 before 0.159.0.
    'Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas': (
      theorems: 103,
      definitions: 0,
    ),
    // 2 refused.
    'Mathlib.RingTheory.Derivation.Basic': (theorems: 63, definitions: 3),
    // 2 refused.
    'Mathlib.RingTheory.Ideal.GoingUp': (theorems: 59, definitions: 0),
    'Mathlib.RingTheory.Ideal.Over': (theorems: 47, definitions: 1),
    // 1 refused.
    'Mathlib.RingTheory.IsTensorProduct': (theorems: 66, definitions: 0),
    'Mathlib.RingTheory.Jacobson.Ideal': (theorems: 41, definitions: 1),
    // 2 refused. 55 before 0.157.0.
    'Mathlib.RingTheory.Localization.Away.Basic': (
      theorems: 59,
      definitions: 1,
    ),
    'Mathlib.RingTheory.Localization.Module': (theorems: 35, definitions: 1),
    'Mathlib.RingTheory.Nilpotent.Basic': (theorems: 30, definitions: 0),
    'Mathlib.RingTheory.Polynomial.Pochhammer': (theorems: 59, definitions: 0),
    'Mathlib.RingTheory.PowerSeries.Inverse': (theorems: 38, definitions: 4),
    // 9 refused.
    'Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots': (
      theorems: 96,
      definitions: 2,
    ),
    'Mathlib.RingTheory.Spectrum.Prime.FreeLocus': (
      theorems: 32,
      definitions: 0,
    ),
    // 4 refused.
    'Mathlib.RingTheory.TensorProduct.Basic': (theorems: 49, definitions: 0),
    // 2 refused.
    'Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors': (
      theorems: 38,
      definitions: 1,
    ),
    // 1 refused.
    'Mathlib.RingTheory.Valuation.ValuationSubring': (
      theorems: 122,
      definitions: 3,
    ),
  });
}
