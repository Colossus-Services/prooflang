// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on commutators, torsion,
/// free and semidirect products, solvable Lie algebras and representations,
/// added in 0.152.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.Group.ModEq': (theorems: 66, definitions: 1),
    'Mathlib.Algebra.Lie.Prod': (theorems: 39, definitions: 1),
    'Mathlib.Algebra.Lie.Solvable': (theorems: 50, definitions: 3),
    'Mathlib.GroupTheory.Commutator.Basic': (theorems: 161, definitions: 8),
    // 2 refused.
    'Mathlib.GroupTheory.Coprod.Basic': (theorems: 206, definitions: 10),
    'Mathlib.GroupTheory.OreLocalization.Basic': (theorems: 81, definitions: 4),
    'Mathlib.GroupTheory.Perm.Fin': (theorems: 72, definitions: 2),
    // 1 refused.
    'Mathlib.GroupTheory.SemidirectProduct': (theorems: 58, definitions: 0),
    'Mathlib.GroupTheory.Torsion': (theorems: 114, definitions: 9),
    // 1 refused.
    'Mathlib.RepresentationTheory.Basic': (theorems: 57, definitions: 7),
    // 17 refused. 76 before 0.153.0, without representations seen as objects.
    'Mathlib.RepresentationTheory.Rep.Basic': (theorems: 118, definitions: 12),
  });
}
