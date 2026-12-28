// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on chains, well-founded
/// relations, partitions, minima and maxima, ordered subtraction, absolute
/// values in ordered groups, supports and indicators, added in 0.149.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.FiniteSupport.Basic': (theorems: 70, definitions: 0),
    'Mathlib.Algebra.Group.Indicator': (theorems: 54, definitions: 0),
    'Mathlib.Algebra.Notation.Support': (theorems: 86, definitions: 2),
    'Mathlib.Algebra.Order.BigOperators.Expect': (theorems: 25, definitions: 0),
    'Mathlib.Algebra.Order.Group.Abs': (theorems: 82, definitions: 0),
    'Mathlib.Algebra.Order.Group.Indicator': (theorems: 56, definitions: 0),
    'Mathlib.Algebra.Order.Ring.Basic': (theorems: 29, definitions: 1),
    'Mathlib.Algebra.Order.Sub.Defs': (theorems: 67, definitions: 0),
    'Mathlib.Algebra.Order.Sub.Unbundled.Basic': (theorems: 57, definitions: 0),
    'Mathlib.Algebra.Order.SuccPred': (theorems: 68, definitions: 0),
    // 3 refused.
    'Mathlib.Order.Hom.BoundedLattice': (theorems: 120, definitions: 0),
    'Mathlib.Order.Hom.WithTopBot': (theorems: 66, definitions: 2),
    'Mathlib.Order.MinMax': (theorems: 54, definitions: 0),
    'Mathlib.Order.OrderIsoNat': (theorems: 31, definitions: 2),
    // 1 refused.
    'Mathlib.Order.Preorder.Chain': (theorems: 73, definitions: 4),
    'Mathlib.Order.Setoid.Partition': (theorems: 59, definitions: 8),
    'Mathlib.Order.SuccPred.Archimedean': (theorems: 50, definitions: 0),
    'Mathlib.Order.WellFounded': (theorems: 75, definitions: 0),
  });
}
