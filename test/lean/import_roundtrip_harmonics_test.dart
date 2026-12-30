// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the zeta function near
/// 1, Hurwitz zeta functions, Chebyshev's functions, Jacobi symbols, the
/// modular group, smooth numbers, Pell's equation, elliptic divisibility
/// sequences, fundamental cones, Liouville numbers and rational functions,
/// added in 0.154.0.
void main() {
  roundTripSuite(const {
    // 1 refused.
    'Mathlib.FieldTheory.RatFunc.Basic': (theorems: 92, definitions: 5),
    'Mathlib.FieldTheory.Relrank': (theorems: 110, definitions: 2),
    'Mathlib.NumberTheory.Chebyshev': (theorems: 84, definitions: 3),
    'Mathlib.NumberTheory.EllipticDivisibilitySequence': (
      theorems: 128,
      definitions: 12,
    ),
    'Mathlib.NumberTheory.Harmonic.ZetaAsymp': (theorems: 52, definitions: 7),
    'Mathlib.NumberTheory.LSeries.HurwitzZetaEven': (
      theorems: 63,
      definitions: 6,
    ),
    'Mathlib.NumberTheory.LSeries.WienerIkehara': (theorems: 4, definitions: 0),
    'Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol': (
      theorems: 48,
      definitions: 1,
    ),
    'Mathlib.NumberTheory.Modular': (theorems: 50, definitions: 3),
    'Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone': (
      theorems: 49,
      definitions: 4,
    ),
    'Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne': (
      theorems: 74,
      definitions: 1,
    ),
    'Mathlib.NumberTheory.PellMatiyasevic': (theorems: 73, definitions: 6),
    'Mathlib.NumberTheory.SmoothNumbers': (theorems: 49, definitions: 3),
    'Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith': (
      theorems: 48,
      definitions: 1,
    ),
  });
}
