// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on matroids, on walks,
/// maps, matchings, density and diameter of graphs, on multigraphs, on partial
/// recursive functions and on first-order substructures, added in 0.153.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Combinatorics.Graph.Basic': (theorems: 99, definitions: 8),
    'Mathlib.Combinatorics.Matroid.Closure': (theorems: 186, definitions: 1),
    'Mathlib.Combinatorics.Matroid.Loop': (theorems: 178, definitions: 5),
    // 2 refused.
    'Mathlib.Combinatorics.Matroid.Map': (theorems: 70, definitions: 3),
    'Mathlib.Combinatorics.SimpleGraph.Acyclic': (theorems: 87, definitions: 1),
    // 4 refused.
    'Mathlib.Combinatorics.SimpleGraph.AdjMatrix': (
      theorems: 67,
      definitions: 2,
    ),
    // 6 refused. 77 before 0.158.0.
    'Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph': (
      theorems: 78,
      definitions: 0,
    ),
    'Mathlib.Combinatorics.SimpleGraph.Density': (theorems: 51, definitions: 4),
    'Mathlib.Combinatorics.SimpleGraph.Diam': (theorems: 78, definitions: 5),
    // 6 refused.
    'Mathlib.Combinatorics.SimpleGraph.Maps': (theorems: 135, definitions: 2),
    // 2 refused. 48 before 0.158.0.
    'Mathlib.Combinatorics.SimpleGraph.Matching': (
      theorems: 49,
      definitions: 5,
    ),
    // 9 refused.
    'Mathlib.Combinatorics.SimpleGraph.Walk.Basic': (
      theorems: 102,
      definitions: 2,
    ),
    'Mathlib.Computability.Partrec': (theorems: 104, definitions: 6),
    // 4 refused. 141 before 0.158.0.
    'Mathlib.ModelTheory.Substructures': (theorems: 142, definitions: 4),
  });
}
