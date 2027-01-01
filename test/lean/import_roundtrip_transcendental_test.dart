// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the exponential,
/// logarithms and trigonometric functions, Fourier series and transforms, the
/// zeta function and Chebyshev polynomials, added in 0.150.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.Ring.Periodic': (theorems: 98, definitions: 2),
    'Mathlib.Analysis.Complex.Exponential': (theorems: 88, definitions: 4),
    'Mathlib.Analysis.Complex.Trigonometric': (theorems: 227, definitions: 14),
    // 1 refused. 54 before 0.153.0.
    'Mathlib.Analysis.Fourier.AddCircle': (theorems: 60, definitions: 1),
    'Mathlib.Analysis.Fourier.FourierTransform': (theorems: 47, definitions: 0),
    'Mathlib.Analysis.MeanInequalities': (theorems: 86, definitions: 0),
    'Mathlib.Analysis.SpecialFunctions.Complex.Log': (
      theorems: 53,
      definitions: 1,
    ),
    'Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic':
        (theorems: 117, definitions: 0),
    'Mathlib.Analysis.SpecialFunctions.Exp': (theorems: 79, definitions: 0),
    'Mathlib.Analysis.SpecialFunctions.Exponential': (
      theorems: 37,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.Log.Base': (
      theorems: 115,
      definitions: 1,
    ),
    'Mathlib.Analysis.SpecialFunctions.Log.NegMulLog': (
      theorems: 38,
      definitions: 1,
    ),
    'Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan': (
      theorems: 72,
      definitions: 2,
    ),
    'Mathlib.NumberTheory.LSeries.RiemannZeta': (theorems: 31, definitions: 4),
    'Mathlib.RingTheory.Polynomial.Chebyshev': (theorems: 140, definitions: 1),
    // None refused. 95 before 0.158.0.
    'Mathlib.Topology.Instances.AddCircle.Defs': (theorems: 97, definitions: 2),
  });
}
