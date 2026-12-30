// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on graphs, lists, finite
/// sets and functions, streams, first-order structures and more of order,
/// added in 0.150.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.BigOperators.Group.List.Basic': (
      theorems: 118,
      definitions: 0,
    ),
    'Mathlib.Algebra.Order.Interval.Finset.SuccPred': (
      theorems: 45,
      definitions: 0,
    ),
    'Mathlib.Combinatorics.Graph.Subgraph': (theorems: 83, definitions: 0),
    'Mathlib.Combinatorics.SimpleGraph.Bipartite': (
      theorems: 58,
      definitions: 0,
    ),
    'Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex': (
      theorems: 77,
      definitions: 7,
    ),
    'Mathlib.Combinatorics.SimpleGraph.Copy': (theorems: 100, definitions: 6),
    'Mathlib.Combinatorics.SimpleGraph.Finite': (theorems: 132, definitions: 7),
    // 1 refused.
    'Mathlib.Data.DFinsupp.BigOperators': (theorems: 72, definitions: 3),
    // 10 refused.
    'Mathlib.Data.Fin.SuccPred': (theorems: 186, definitions: 3),
    'Mathlib.Data.Finset.Option': (theorems: 29, definitions: 1),
    // 1 refused. 31 before 0.152.0.
    'Mathlib.Data.Finset.Preimage': (theorems: 33, definitions: 0),
    // 1 refused.
    'Mathlib.Data.Finsupp.Single': (theorems: 75, definitions: 0),
    'Mathlib.Data.Finsupp.ToDFinsupp': (theorems: 34, definitions: 1),
    'Mathlib.Data.Finsupp.Weight': (theorems: 35, definitions: 1),
    // None refused. 31 before 0.153.0.
    'Mathlib.Data.List.Perm.Basic': (theorems: 33, definitions: 0),
    'Mathlib.Data.List.Sort': (theorems: 201, definitions: 9),
    // 4 refused.
    'Mathlib.Data.Multiset.Defs': (theorems: 33, definitions: 3),
    // 8 refused. 106 before 0.151.0.
    'Mathlib.Data.Part': (theorems: 154, definitions: 7),
    // None refused. 134 before 0.151.0.
    'Mathlib.Data.Stream.Init': (theorems: 149, definitions: 1),
    // 2 refused. 132 before 0.151.0, 136 before 0.152.0.
    'Mathlib.ModelTheory.Semantics': (theorems: 137, definitions: 4),
    'Mathlib.Order.Defs.Unbundled': (theorems: 107, definitions: 9),
    'Mathlib.Order.Disjointed': (theorems: 31, definitions: 1),
    'Mathlib.Order.InitialSeg': (theorems: 95, definitions: 6),
    // 1 refused.
    'Mathlib.Order.Interval.Finset.Fin': (theorems: 179, definitions: 0),
    'Mathlib.Order.OrderDual': (theorems: 38, definitions: 3),
    'Mathlib.Order.Partition.Finpartition': (theorems: 88, definitions: 2),
    // None refused. 31 before 0.152.0.
    'Mathlib.Order.PiLex': (theorems: 32, definitions: 1),
    'Mathlib.Order.RelClasses': (theorems: 147, definitions: 4),
    // 5 refused.
    'Mathlib.Order.Sublattice': (theorems: 97, definitions: 1),
    'Mathlib.Order.Sum.Order': (theorems: 97, definitions: 3),
  });
}
