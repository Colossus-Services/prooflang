// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on finite automata, walks in
/// graphs, hypergraphs, matroid minors, sets without arithmetic progressions,
/// Freiman homomorphisms, shadows of set families, polynomial functors, bitwise
/// operations and block matrices, added in 0.155.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Combinatorics.Additive.AP.Three.Behrend': (
      theorems: 46,
      definitions: 4,
    ),
    'Mathlib.Combinatorics.Additive.AP.Three.Defs': (
      theorems: 72,
      definitions: 0,
    ),
    'Mathlib.Combinatorics.Additive.FreimanHom': (theorems: 86, definitions: 0),
    'Mathlib.Combinatorics.Hypergraph.Basic': (theorems: 52, definitions: 8),
    'Mathlib.Combinatorics.Matroid.Minor.Delete': (
      theorems: 49,
      definitions: 1,
    ),
    'Mathlib.Combinatorics.Matroid.Rank.Finite': (theorems: 43, definitions: 1),
    'Mathlib.Combinatorics.SetFamily.Shadow': (theorems: 33, definitions: 2),
    'Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity': (
      theorems: 35,
      definitions: 2,
    ),
    'Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform': (
      theorems: 39,
      definitions: 3,
    ),
    // 7 refused.
    'Mathlib.Combinatorics.SimpleGraph.Walk.Maps': (
      theorems: 40,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks': (
      theorems: 34,
      definitions: 1,
    ),
    // None refused. 46 before 0.157.0, 50 before 0.162.0.
    'Mathlib.Computability.DFA': (theorems: 51, definitions: 8),
    // 4 refused. 46 before 0.157.0.
    'Mathlib.Computability.NFA': (theorems: 54, definitions: 8),
    'Mathlib.Data.Finset.Empty': (theorems: 36, definitions: 2),
    'Mathlib.Data.Finset.Grade': (theorems: 37, definitions: 0),
    // 14 refused.
    'Mathlib.Data.Finset.NoncommProd': (theorems: 58, definitions: 2),
    'Mathlib.Data.Fintype.Sets': (theorems: 48, definitions: 9),
    'Mathlib.Data.Int.Log': (theorems: 36, definitions: 2),
    'Mathlib.Data.List.Destutter': (theorems: 33, definitions: 0),
    'Mathlib.Data.Matrix.ColumnRowPartitioned': (theorems: 44, definitions: 6),
    'Mathlib.Data.Multiset.Count': (theorems: 44, definitions: 1),
    'Mathlib.Data.Nat.Bitwise': (theorems: 39, definitions: 0),
    // 4 refused.
    'Mathlib.Data.PFunctor.Univariate.M': (theorems: 53, definitions: 11),
    // 7 refused.
    'Mathlib.Data.Set.PowersetCard': (theorems: 28, definitions: 0),
  });
}
