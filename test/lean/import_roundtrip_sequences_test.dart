// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on sequences, finite sets
/// and multisets, paths and subgraphs of graphs, partial equivalences and
/// satisfiable theories, added in 0.151.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Combinatorics.Pigeonhole': (theorems: 30, definitions: 0),
    // None refused. 43 before 0.162.0.
    'Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite': (
      theorems: 44,
      definitions: 2,
    ),
    'Mathlib.Combinatorics.SimpleGraph.CycleGraph': (
      theorems: 25,
      definitions: 0,
    ),
    // 5 refused.
    'Mathlib.Combinatorics.SimpleGraph.Paths': (theorems: 250, definitions: 2),
    // 5 refused.
    'Mathlib.Combinatorics.SimpleGraph.Subgraph': (
      theorems: 222,
      definitions: 11,
    ),
    // 2 refused.
    'Mathlib.Data.Finset.Pi': (theorems: 26, definitions: 2),
    'Mathlib.Data.Finset.Sym': (theorems: 48, definitions: 0),
    'Mathlib.Data.Multiset.Dedup': (theorems: 27, definitions: 0),
    'Mathlib.Data.Multiset.FinsetOps': (theorems: 49, definitions: 1),
    'Mathlib.Data.Option.NAry': (theorems: 32, definitions: 1),
    'Mathlib.Data.Seq.Basic': (theorems: 129, definitions: 3),
    'Mathlib.Data.Set.Monotone': (theorems: 43, definitions: 0),
    'Mathlib.Data.Set.NAry': (theorems: 70, definitions: 0),
    'Mathlib.Logic.Equiv.PartialEquiv': (theorems: 205, definitions: 7),
    'Mathlib.Logic.Function.Defs': (theorems: 42, definitions: 8),
    'Mathlib.ModelTheory.Satisfiability': (theorems: 44, definitions: 6),
  });
}
