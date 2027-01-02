// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on Turing machines, maps of
/// first-order languages, compressions and shattering of set families, triangles
/// and deletions in graphs, monomial orders, symmetric powers of lists, conjugate
/// functions, Birkhoff sums and the rank of a set, added in 0.157.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Combinatorics.Graph.Delete': (theorems: 36, definitions: 1),
    'Mathlib.Combinatorics.SetFamily.Compression.UV': (
      theorems: 25,
      definitions: 3,
    ),
    'Mathlib.Combinatorics.SetFamily.Shatter': (theorems: 26, definitions: 2),
    'Mathlib.Combinatorics.SimpleGraph.Regularity.Bound': (
      theorems: 25,
      definitions: 3,
    ),
    'Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite': (
      theorems: 35,
      definitions: 0,
    ),
    // 10 refused.
    'Mathlib.Computability.TuringMachine.PostTuringMachine': (
      theorems: 67,
      definitions: 18,
    ),
    'Mathlib.Data.Finsupp.MonomialOrder.DegLex': (theorems: 28, definitions: 4),
    'Mathlib.Data.Int.Fib.Basic': (theorems: 23, definitions: 1),
    'Mathlib.Data.List.Sym': (theorems: 27, definitions: 0),
    'Mathlib.Data.Multiset.Replicate': (theorems: 29, definitions: 1),
    // 1 refused.
    'Mathlib.Data.Semiquot': (theorems: 29, definitions: 6),
    'Mathlib.Data.Set.Disjoint': (theorems: 32, definitions: 0),
    'Mathlib.Dynamics.BirkhoffSum.Basic': (theorems: 28, definitions: 1),
    'Mathlib.Logic.Equiv.Sum': (theorems: 39, definitions: 5),
    'Mathlib.Logic.Function.Conjugate': (theorems: 28, definitions: 3),
    // 4 refused. 27 before 0.159.0.
    'Mathlib.ModelTheory.DirectLimit': (theorems: 29, definitions: 1),
    // 2 refused. 65 before 0.159.0.
    'Mathlib.ModelTheory.LanguageMap': (theorems: 80, definitions: 14),
    'Mathlib.SetTheory.ZFC.Rank': (theorems: 29, definitions: 0),
  });
}
