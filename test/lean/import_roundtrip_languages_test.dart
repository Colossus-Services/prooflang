// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the terms and formulas of
/// first-order languages, their equivalence, finitely generated structures,
/// semilinear sets, fixed points, circular orders, order completions, the
/// Jordan–Hölder theorem and relative upper sets, added in 0.155.0.
void main() {
  roundTripSuite(const {
    'Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic': (
      theorems: 17,
      definitions: 0,
    ),
    'Mathlib.ModelTheory.Equivalence': (theorems: 39, definitions: 2),
    'Mathlib.ModelTheory.FinitelyGenerated': (theorems: 46, definitions: 2),
    // 2 refused.
    'Mathlib.ModelTheory.PartialEquiv': (theorems: 41, definitions: 9),
    // 10 refused.
    'Mathlib.ModelTheory.Syntax': (theorems: 64, definitions: 44),
    'Mathlib.Order.Circular': (theorems: 51, definitions: 4),
    'Mathlib.Order.Completion': (theorems: 39, definitions: 2),
    'Mathlib.Order.CountableSupClosed': (theorems: 80, definitions: 0),
    'Mathlib.Order.Defs.Lattice': (theorems: 94, definitions: 3),
    'Mathlib.Order.Filter.ENNReal': (theorems: 34, definitions: 0),
    'Mathlib.Order.FixedPoints': (theorems: 37, definitions: 0),
    'Mathlib.Order.Interval.Finset.SuccPred': (theorems: 45, definitions: 0),
    'Mathlib.Order.Interval.Set.Pi': (theorems: 64, definitions: 0),
    'Mathlib.Order.JordanHolder': (theorems: 44, definitions: 0),
    'Mathlib.Order.UpperLower.Relative': (theorems: 36, definitions: 0),
    'Mathlib.SetTheory.Ordinal.FixedPointApproximants': (
      theorems: 39,
      definitions: 0,
    ),
  });
}
