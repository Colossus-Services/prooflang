// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on holomorphic functions:
/// the maximum modulus principle, conformal maps, primitives on a disc, Poisson's
/// formula, real derivatives, the order of ℂ, derivatives of the logarithm,
/// products by sums of logarithms, the series of sine and cosine and Dedekind's
/// η, added in 0.162.0.
void main() {
  roundTripSuite(const {
    // None refused in these ten.
    'Mathlib.Analysis.Complex.AbsMax': (theorems: 22, definitions: 0),
    'Mathlib.Analysis.Complex.Conformal': (theorems: 20, definitions: 0),
    'Mathlib.Analysis.Complex.HasPrimitives': (theorems: 12, definitions: 2),
    'Mathlib.Analysis.Complex.Order': (theorems: 24, definitions: 0),
    'Mathlib.Analysis.Complex.Poisson': (theorems: 16, definitions: 2),
    'Mathlib.Analysis.Complex.RealDeriv': (theorems: 21, definitions: 0),
    'Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv': (
      theorems: 21,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.Log.Summable': (
      theorems: 21,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.Trigonometric.Series': (
      theorems: 21,
      definitions: 0,
    ),
    'Mathlib.NumberTheory.ModularForms.DedekindEta': (
      theorems: 20,
      definitions: 1,
    ),
  });
}
