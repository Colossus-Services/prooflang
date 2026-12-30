// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on finite root systems,
/// Coxeter groups and their length, permutations and alternating groups, multiple
/// transitivity, special linear and unitary groups, traces and integer powers of
/// matrices, and orthogonality of bilinear forms, added in 0.155.0.
void main() {
  roundTripSuite(const {
    'Mathlib.GroupTheory.Coxeter.Basic': (theorems: 52, definitions: 8),
    'Mathlib.GroupTheory.Coxeter.Length': (theorems: 36, definitions: 3),
    'Mathlib.GroupTheory.GroupAction.MultipleTransitivity': (
      theorems: 56,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.GroupTheory.Perm.Centralizer': (theorems: 48, definitions: 1),
    // 1 refused.
    'Mathlib.GroupTheory.Perm.Cycle.Concrete': (theorems: 41, definitions: 1),
    // 1 refused.
    'Mathlib.GroupTheory.Perm.List': (theorems: 37, definitions: 1),
    'Mathlib.GroupTheory.SpecificGroups.Alternating': (
      theorems: 40,
      definitions: 0,
    ),
    'Mathlib.LinearAlgebra.BilinearForm.Orthogonal': (
      theorems: 35,
      definitions: 2,
    ),
    // 1 refused.
    'Mathlib.LinearAlgebra.CliffordAlgebra.Contraction': (
      theorems: 36,
      definitions: 0,
    ),
    'Mathlib.LinearAlgebra.Matrix.Trace': (theorems: 43, definitions: 2),
    'Mathlib.LinearAlgebra.Matrix.ZPow': (theorems: 39, definitions: 0),
    'Mathlib.LinearAlgebra.RootSystem.Chain': (theorems: 38, definitions: 1),
    // 2 refused.
    'Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear': (
      theorems: 42,
      definitions: 2,
    ),
    // 3 refused.
    'Mathlib.LinearAlgebra.RootSystem.Finite.G2': (
      theorems: 55,
      definitions: 4,
    ),
    // 1 refused.
    'Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate': (
      theorems: 36,
      definitions: 0,
    ),
    'Mathlib.LinearAlgebra.SpecialLinearGroup': (theorems: 41, definitions: 0),
    'Mathlib.LinearAlgebra.UnitaryGroup': (theorems: 40, definitions: 4),
  });
}
