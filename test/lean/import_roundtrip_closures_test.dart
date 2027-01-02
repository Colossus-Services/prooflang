// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on closure operators,
/// upper and lower sets, sets closed under suprema, operations on sets, finite
/// types and sets, encodable types and nonnegative reals, added in 0.148.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Basic.NNReal.Basic': (theorems: 52, definitions: 0),
    'Mathlib.Data.EReal.Inv': (theorems: 85, definitions: 0),
    // 1 refused. 45 before 0.150.0.
    'Mathlib.Data.Fin.VecNotation': (theorems: 47, definitions: 6),
    'Mathlib.Data.Finset.Defs': (theorems: 64, definitions: 2),
    'Mathlib.Data.Finset.Sort': (theorems: 45, definitions: 3),
    'Mathlib.Data.Finsupp.Order': (theorems: 48, definitions: 1),
    // 2 refused.
    'Mathlib.Data.Fintype.Basic': (theorems: 26, definitions: 4),
    // 4 refused.
    'Mathlib.Data.Fintype.Pi': (theorems: 27, definitions: 1),
    'Mathlib.Data.Nat.Find': (theorems: 32, definitions: 1),
    'Mathlib.Data.Rat.Floor': (theorems: 31, definitions: 0),
    'Mathlib.Data.Set.Operations': (theorems: 52, definitions: 20),
    // 31 before 0.150.0: `piecewise_comp` is at an instance given by hand.
    'Mathlib.Data.Set.Piecewise': (theorems: 32, definitions: 0),
    // None refused. 39 before 0.150.0, 40 before 0.159.0.
    'Mathlib.Data.Subtype': (theorems: 43, definitions: 2),
    'Mathlib.Logic.Encodable.Basic': (theorems: 55, definitions: 15),
    'Mathlib.Order.Closure': (theorems: 93, definitions: 6),
    'Mathlib.Order.CompleteLattice.Finset': (theorems: 46, definitions: 0),
    'Mathlib.Order.Interval.Set.OrdConnected': (theorems: 57, definitions: 0),
    'Mathlib.Order.Lattice.Nat': (theorems: 35, definitions: 0),
    'Mathlib.Order.SupClosed': (theorems: 133, definitions: 3),
    'Mathlib.Order.UpperLower.Basic': (theorems: 86, definitions: 0),
    'Mathlib.Order.UpperLower.Closure': (theorems: 88, definitions: 0),
  });
}
