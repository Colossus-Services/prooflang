// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on normed spaces, the
/// complex numbers, Euclidean space, limits, roots and powers, and the
/// integral over an interval, added in 0.145.0.
void main() {
  roundTripSuite(const {
    // None refused, but for the modules that say otherwise.
    'Mathlib.Topology.Order.Basic': (theorems: 114, definitions: 1),
    // 1 refused.
    'Mathlib.Topology.Separation.Regular': (theorems: 100, definitions: 0),
    'Mathlib.Topology.Algebra.Module.Equiv.Basic': (
      theorems: 127,
      definitions: 3,
    ),
    'Mathlib.Analysis.Normed.Module.Basic': (theorems: 51, definitions: 3),
    'Mathlib.Analysis.Normed.Module.FiniteDimension': (
      theorems: 62,
      definitions: 1,
    ),
    // None refused. 143 before 0.151.0.
    'Mathlib.Analysis.Calculus.ContDiff.Operations': (
      theorems: 145,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecificLimits.Basic': (theorems: 87, definitions: 0),
    'Mathlib.Analysis.SpecificLimits.Normed': (theorems: 115, definitions: 1),
    // 1 refused.
    'Mathlib.Analysis.Real.Sqrt': (theorems: 108, definitions: 1),
    'Mathlib.Analysis.SpecialFunctions.Pow.NNReal': (
      theorems: 223,
      definitions: 1,
    ),
    // Its order is an instance only where `ComplexOrder` is open, so the
    // theorems on it state it.
    'Mathlib.Analysis.Complex.Basic': (theorems: 128, definitions: 5),
    // None refused. 263 before 0.162.0, without casts of naturals and integers
    // (`conj_natCast`). The order as in `Complex.Basic`.
    'Mathlib.Analysis.RCLike.Basic': (theorems: 275, definitions: 8),
    // 3 refused. 116 before 0.148.0, without those on direct sums
    // (`DirectSum.IsInternal`), 121 before 0.162.0. `EuclideanSpace` is seen as
    // the `PiLp 2` it abbreviates.
    'Mathlib.Analysis.InnerProductSpace.PiL2': (theorems: 122, definitions: 1),
    'Mathlib.MeasureTheory.Constructions.BorelSpace.Basic': (
      theorems: 104,
      definitions: 3,
    ),
    'Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic': (
      theorems: 211,
      definitions: 2,
    ),
  });
}
