// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on functions of bounded
/// variation, Taylor's theorem, logarithmic derivatives, slopes of convex
/// functions, the Bohr–Mollerup theorem, Gaussian integrals, polar coordinates
/// and derivatives of modular forms, added in 0.158.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Analysis.BoundedVariation': (theorems: 30, definitions: 0),
    // None refused.
    'Mathlib.Analysis.Calculus.DiffContOnCl': (theorems: 26, definitions: 0),
    // None refused.
    'Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap': (
      theorems: 24,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.Analysis.Calculus.LogDeriv': (theorems: 28, definitions: 1),
    // None refused.
    'Mathlib.Analysis.Calculus.Taylor': (theorems: 25, definitions: 3),
    // None refused.
    'Mathlib.Analysis.Convex.Slope': (theorems: 25, definitions: 0),
    // None refused.
    'Mathlib.Analysis.Normed.Module.Convex': (theorems: 26, definitions: 0),
    // None refused.
    'Mathlib.Analysis.RCLike.Sqrt': (theorems: 24, definitions: 2),
    // None refused.
    'Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup': (
      theorems: 25,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform': (
      theorems: 24,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.Analysis.SpecialFunctions.PolarCoord': (
      theorems: 28,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv': (
      theorems: 25,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.InformationTheory.KullbackLeibler.KLFun': (
      theorems: 25,
      definitions: 1,
    ),
    // 1 refused.
    'Mathlib.NumberTheory.ModularForms.Derivative': (
      theorems: 22,
      definitions: 2,
    ),
  });
}
