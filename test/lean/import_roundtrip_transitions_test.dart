// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the transitions of a
/// machine, one with stacks among them, compressed and intersecting families of
/// sets, the ends of a graph, lists from a function, and intervals of ℤ, added
/// in 0.158.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Combinatorics.SetFamily.Compression.Down': (
      theorems: 24,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.Combinatorics.SetFamily.Intersecting': (
      theorems: 24,
      definitions: 2,
    ),
    // 2 refused.
    'Mathlib.Combinatorics.SimpleGraph.Ends.Defs': (
      theorems: 28,
      definitions: 4,
    ),
    // None refused.
    'Mathlib.Computability.StateTransition': (theorems: 33, definitions: 4),
    // 8 refused.
    'Mathlib.Computability.TuringMachine.StackTuringMachine': (
      theorems: 65,
      definitions: 13,
    ),
    // None refused.
    'Mathlib.Data.Int.Interval': (theorems: 24, definitions: 0),
    // None refused.
    'Mathlib.Data.List.OfFn': (theorems: 27, definitions: 0),
    // None refused.
    'Mathlib.Data.PNat.Defs': (theorems: 27, definitions: 7),
  });
}
