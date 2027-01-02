// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on resultants, contents and
/// Taylor expansions of polynomials, symmetric polynomials, multivariate power
/// series, Hahn series, radicals and Witt vectors, added in 0.152.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.MvPolynomial.Expand': (theorems: 33, definitions: 1),
    'Mathlib.Algebra.Polynomial.Expand': (theorems: 44, definitions: 1),
    'Mathlib.Algebra.Polynomial.Taylor': (theorems: 36, definitions: 0),
    // 1 refused.
    'Mathlib.RingTheory.HahnSeries.Summable': (theorems: 90, definitions: 0),
    // None refused. 51 before 0.162.0.
    'Mathlib.RingTheory.MvPolynomial.Symmetric.Defs': (
      theorems: 52,
      definitions: 9,
    ),
    'Mathlib.RingTheory.MvPowerSeries.Order': (theorems: 78, definitions: 4),
    // 1 refused. 86 before 0.157.0.
    'Mathlib.RingTheory.MvPowerSeries.Substitution': (
      theorems: 89,
      definitions: 2,
    ),
    'Mathlib.RingTheory.Polynomial.Content': (theorems: 50, definitions: 2),
    'Mathlib.RingTheory.Polynomial.Resultant.Basic': (
      theorems: 64,
      definitions: 3,
    ),
    'Mathlib.RingTheory.Polynomial.ScaleRoots': (theorems: 42, definitions: 1),
    'Mathlib.RingTheory.Radical.Basic': (theorems: 58, definitions: 3),
    'Mathlib.RingTheory.WittVector.Truncated': (theorems: 41, definitions: 8),
  });
}
