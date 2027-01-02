// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the circuits, ranks and
/// minors of matroids, walks and Hamiltonian cycles, Young diagrams, the
/// colexicographic order, primitive recursion, Turing machine tapes, the
/// Akra–Bazzi theorem and first-order languages, added in 0.154.0.
void main() {
  roundTripSuite(const {
    // 2 refused.
    'Mathlib.Combinatorics.Colex': (theorems: 59, definitions: 3),
    'Mathlib.Combinatorics.Matroid.Basic': (theorems: 195, definitions: 4),
    'Mathlib.Combinatorics.Matroid.Circuit': (theorems: 97, definitions: 3),
    'Mathlib.Combinatorics.Matroid.Constructions': (
      theorems: 52,
      definitions: 3,
    ),
    'Mathlib.Combinatorics.Matroid.Minor.Contract': (
      theorems: 102,
      definitions: 1,
    ),
    'Mathlib.Combinatorics.Matroid.Minor.Restrict': (
      theorems: 83,
      definitions: 3,
    ),
    'Mathlib.Combinatorics.Matroid.Rank.Cardinal': (
      theorems: 60,
      definitions: 2,
    ),
    'Mathlib.Combinatorics.Matroid.Rank.ENat': (theorems: 116, definitions: 2),
    'Mathlib.Combinatorics.SimpleGraph.Hamiltonian': (
      theorems: 82,
      definitions: 3,
    ),
    // 5 refused.
    'Mathlib.Combinatorics.SimpleGraph.Walk.Decomp': (
      theorems: 53,
      definitions: 1,
    ),
    // 6 refused.
    'Mathlib.Combinatorics.SimpleGraph.Walk.Operations': (
      theorems: 153,
      definitions: 4,
    ),
    'Mathlib.Combinatorics.SimpleGraph.Walk.Traversal': (
      theorems: 49,
      definitions: 2,
    ),
    // None refused. 44 before 0.159.0.
    'Mathlib.Combinatorics.Young.YoungDiagram': (theorems: 59, definitions: 5),
    // 3 refused.
    'Mathlib.Computability.AkraBazzi.SumTransform': (
      theorems: 75,
      definitions: 6,
    ),
    'Mathlib.Computability.Primrec.Basic': (theorems: 137, definitions: 3),
    'Mathlib.Computability.Primrec.List': (theorems: 92, definitions: 2),
    // 2 refused.
    'Mathlib.Computability.TuringMachine.Tape': (theorems: 73, definitions: 13),
    'Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs': (
      theorems: 46,
      definitions: 4,
    ),
    // 2 refused.
    'Mathlib.ModelTheory.Basic': (theorems: 126, definitions: 7),
    'Mathlib.ModelTheory.Complexity': (theorems: 57, definitions: 0),
  });
}
