// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on positive linear maps, the
/// nonnegative elements of an ordered type, sums over intervals, ordered
/// multisets, order embeddings as a category, algebraic independence and closure,
/// localized submodules, dimensions under localization and well-known power
/// series, added in 0.162.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite': (
      theorems: 40,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.Algebra.Order.Group.Multiset': (theorems: 25, definitions: 5),
    // None refused.
    'Mathlib.Algebra.Order.Module.PositiveLinearMap': (
      theorems: 29,
      definitions: 0,
    ),
    // 8 refused.
    'Mathlib.Algebra.Order.Nonneg.Basic': (theorems: 14, definitions: 2),
    // None refused.
    'Mathlib.FieldTheory.AlgebraicClosure': (theorems: 24, definitions: 0),
    // None refused.
    'Mathlib.LinearAlgebra.Dimension.Localization': (
      theorems: 22,
      definitions: 0,
    ),
    // 5 refused.
    'Mathlib.Order.Category.PartOrdEmb': (theorems: 41, definitions: 2),
    // None refused.
    'Mathlib.RingTheory.AlgebraicIndependent.Defs': (
      theorems: 25,
      definitions: 3,
    ),
    // None refused.
    'Mathlib.RingTheory.Localization.Submodule': (theorems: 21, definitions: 0),
    // None refused.
    'Mathlib.RingTheory.PowerSeries.WellKnown': (theorems: 21, definitions: 3),
  });
}
