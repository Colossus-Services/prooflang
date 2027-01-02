// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on heights of ideals,
/// lengths and span ranks of modules, filtrations, idempotents, integral
/// closures, congruences, coalgebras and lattices, added in 0.152.0.
void main() {
  roundTripSuite(const {
    // 2 refused.
    'Mathlib.Algebra.DirectSum.Basic': (theorems: 54, definitions: 9),
    'Mathlib.Algebra.Module.SpanRank': (theorems: 55, definitions: 3),
    'Mathlib.Algebra.Module.ZLattice.Basic': (theorems: 62, definitions: 2),
    'Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra': (
      theorems: 36,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.RingTheory.Bialgebra.Equiv': (theorems: 49, definitions: 3),
    'Mathlib.RingTheory.Coalgebra.CoassocSimps': (theorems: 45, definitions: 0),
    // 14 refused.
    'Mathlib.RingTheory.Congruence.Hom': (theorems: 57, definitions: 1),
    'Mathlib.RingTheory.Filtration': (theorems: 43, definitions: 0),
    // 2 refused. 36 before 0.154.0.
    'Mathlib.RingTheory.GradedAlgebra.RingHom': (theorems: 42, definitions: 3),
    // None refused. 48 before 0.159.0, 49 before 0.162.0.
    'Mathlib.RingTheory.Ideal.Height': (theorems: 50, definitions: 0),
    'Mathlib.RingTheory.Idempotents': (theorems: 60, definitions: 0),
    'Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic': (
      theorems: 87,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.RingTheory.Jacobson.Ring': (theorems: 34, definitions: 0),
    // None refused. 37 before 0.153.0.
    'Mathlib.RingTheory.Length': (theorems: 38, definitions: 0),
    // 8 refused.
    'Mathlib.RingTheory.NonUnitalSubsemiring.Basic': (
      theorems: 106,
      definitions: 3,
    ),
  });
}
