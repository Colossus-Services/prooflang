// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the Krull dimension of
/// orders, series of a relation, modular lattices, cofinal sets, pointwise
/// operations on filters, ZFC sets and cofinalities, added in 0.153.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Order.Antisymmetrization': (theorems: 84, definitions: 3),
    'Mathlib.Order.Cofinal': (theorems: 35, definitions: 0),
    'Mathlib.Order.ConditionallyCompleteLattice.WithTop': (
      theorems: 45,
      definitions: 2,
    ),
    'Mathlib.Order.DirSupClosed': (theorems: 81, definitions: 4),
    'Mathlib.Order.Filter.Pointwise': (theorems: 318, definitions: 0),
    // 11 refused.
    'Mathlib.Order.Fin.Tuple': (theorems: 27, definitions: 0),
    'Mathlib.Order.Interval.Multiset': (theorems: 58, definitions: 8),
    'Mathlib.Order.KrullDimension': (theorems: 143, definitions: 1),
    'Mathlib.Order.ModularLattice': (theorems: 73, definitions: 0),
    // 15 refused. 127 before 0.158.0.
    'Mathlib.Order.RelSeries': (theorems: 138, definitions: 8),
    'Mathlib.Order.UpperLower.CompleteLattice': (theorems: 116, definitions: 3),
    // 3 refused.
    'Mathlib.SetTheory.Cardinal.Cofinality.Ordinal': (
      theorems: 54,
      definitions: 0,
    ),
    'Mathlib.SetTheory.Cardinal.Ordinal': (theorems: 31, definitions: 0),
    // None refused. 102 before 0.159.0.
    'Mathlib.SetTheory.ZFC.Basic': (theorems: 105, definitions: 15),
  });
}
