// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on unramified algebras,
/// presentations of algebras, Witt vectors, discrete valuations, relative norms
/// of ideals, bialgebra homomorphisms, adic completions, conjugate roots and
/// Galois groups, added in 0.155.0.
void main() {
  roundTripSuite(const {
    'Mathlib.FieldTheory.Galois.IsGaloisGroup': (theorems: 45, definitions: 2),
    'Mathlib.FieldTheory.Minpoly.IsConjRoot': (theorems: 37, definitions: 0),
    // 2 refused.
    'Mathlib.RingTheory.AdicCompletion.Functoriality': (
      theorems: 36,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.RingTheory.Bialgebra.Hom': (theorems: 59, definitions: 1),
    'Mathlib.RingTheory.Congruence.Basic': (theorems: 42, definitions: 0),
    // 7 refused.
    'Mathlib.RingTheory.Extension.Basic': (theorems: 55, definitions: 2),
    // 10 refused.
    'Mathlib.RingTheory.Extension.Generators': (theorems: 73, definitions: 3),
    // 3 refused.
    'Mathlib.RingTheory.Extension.Presentation.Basic': (
      theorems: 36,
      definitions: 4,
    ),
    // 4 refused.
    'Mathlib.RingTheory.GradedAlgebra.AlgHom': (theorems: 52, definitions: 0),
    'Mathlib.RingTheory.Ideal.Norm.RelNorm': (theorems: 38, definitions: 0),
    // 4 refused.
    'Mathlib.RingTheory.MvPowerSeries.Equiv': (theorems: 30, definitions: 1),
    'Mathlib.RingTheory.MvPowerSeries.Rename': (theorems: 33, definitions: 2),
    // 1 refused.
    'Mathlib.RingTheory.NonUnitalSubring.Defs': (theorems: 48, definitions: 0),
    'Mathlib.RingTheory.Unramified.Finite': (theorems: 36, definitions: 2),
    // 2 refused.
    'Mathlib.RingTheory.Valuation.Discrete.Basic': (
      theorems: 43,
      definitions: 3,
    ),
    'Mathlib.RingTheory.WittVector.Basic': (theorems: 25, definitions: 2),
    'Mathlib.RingTheory.WittVector.Defs': (theorems: 40, definitions: 15),
  });
}
