// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the complex,
/// nonnegative, extended and irrational numbers, functions of finite support,
/// unordered pairs, relations, well-founded sets, finite intervals and graph
/// cliques, added in 0.146.0.
void main() {
  roundTripSuite(const {
    // None refused, but for the modules that say otherwise.
    'Mathlib.Basic.Complex.Basic': (theorems: 188, definitions: 8),
    // 1 refused. 174 before 0.151.0.
    'Mathlib.Basic.NNReal.Defs': (theorems: 175, definitions: 4),
    'Mathlib.Data.EReal.Operations': (theorems: 148, definitions: 0),
    'Mathlib.NumberTheory.Real.Irrational': (theorems: 114, definitions: 1),
    'Mathlib.Data.Finsupp.Basic': (theorems: 215, definitions: 6),
    // 8 refused.
    'Mathlib.Data.DFinsupp.Defs': (theorems: 152, definitions: 1),
    // 9 refused, most on an eliminator (`fromRelNdrec`) or on `inferInstance`.
    // 138 before 0.152.0.
    'Mathlib.Data.Sym.Sym2': (theorems: 141, definitions: 12),
    // 3 refused.
    'Mathlib.Basic.Rel': (theorems: 154, definitions: 9),
    'Mathlib.Order.WellFoundedSet': (theorems: 123, definitions: 6),
    'Mathlib.Order.Interval.Finset.Basic': (theorems: 264, definitions: 0),
    // 5 refused.
    'Mathlib.Combinatorics.SimpleGraph.Clique': (
      theorems: 159,
      definitions: 10,
    ),
  });
}
