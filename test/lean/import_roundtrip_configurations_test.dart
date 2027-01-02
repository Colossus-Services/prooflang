// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the configurations of a
/// Turing machine, counting a relation twice, Fraïssé limits, vectors, lists read
/// with a default, and functions of finite support, added in 0.159.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Combinatorics.Enumerative.DoubleCounting': (
      theorems: 23,
      definitions: 2,
    ),
    // 10 refused.
    'Mathlib.Computability.TuringMachine.Config': (
      theorems: 57,
      definitions: 11,
    ),
    // None refused.
    'Mathlib.Data.DFinsupp.NeLocus': (theorems: 23, definitions: 0),
    // None refused.
    'Mathlib.Data.Fin.Rev': (theorems: 24, definitions: 1),
    // None refused.
    'Mathlib.Data.Finsupp.Option': (theorems: 26, definitions: 1),
    // None refused.
    'Mathlib.Data.List.GetD': (theorems: 23, definitions: 0),
    // None refused.
    'Mathlib.Data.Rat.Cast.CharZero': (theorems: 23, definitions: 2),
    // None refused.
    'Mathlib.Data.ULift': (theorems: 23, definitions: 0),
    // 2 refused.
    'Mathlib.Data.Vector3': (theorems: 21, definitions: 7),
    // None refused.
    'Mathlib.ModelTheory.Fraisse': (theorems: 32, definitions: 5),
  });
}
