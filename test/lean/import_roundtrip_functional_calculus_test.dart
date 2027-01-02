// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the continuous functional
/// calculus, derivatives of pairs and of the square root, maps near a linear one,
/// the proximity function of value distribution, Sobolev spaces, the discrete
/// Fourier transform and seminorms from bounded functions, added in 0.160.0.
void main() {
  roundTripSuite(const {
    // 5 refused.
    'Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral': (
      theorems: 19,
      definitions: 0,
    ),
    // 4 refused. 14 before 0.162.0.
    'Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range': (
      theorems: 20,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.Analysis.Calculus.Deriv.Prod': (theorems: 22, definitions: 0),
    // None refused.
    'Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn': (
      theorems: 27,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic': (
      theorems: 22,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.Analysis.Distribution.DerivNotation': (
      theorems: 27,
      definitions: 1,
    ),
    // 4 refused.
    'Mathlib.Analysis.Distribution.Sobolev': (theorems: 18, definitions: 1),
    // None refused.
    'Mathlib.Analysis.Fourier.ZMod': (theorems: 19, definitions: 0),
    // None refused.
    'Mathlib.Analysis.Normed.Unbundled.SeminormFromBounded': (
      theorems: 23,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.Analysis.SpecialFunctions.Sqrt': (theorems: 22, definitions: 0),
  });
}
