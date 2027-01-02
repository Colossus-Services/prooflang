// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on valuation rings,
/// associated primes, local properties of submodules, the Wedderburn–Artin
/// theorem, maps of prime spectra and Chevalley's theorem, characters of
/// representations, bases and weights of Lie algebras, and irreducible root
/// systems, added in 0.160.0.
void main() {
  roundTripSuite(const {
    // 2 refused.
    'Mathlib.Algebra.Lie.Basis.Basic': (theorems: 34, definitions: 0),
    // 6 refused.
    'Mathlib.Algebra.Lie.Weights.IsSimple': (theorems: 12, definitions: 0),
    // None refused.
    'Mathlib.LinearAlgebra.RootSystem.Irreducible': (
      theorems: 27,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.RepresentationTheory.Character': (theorems: 22, definitions: 0),
    // None refused.
    'Mathlib.RingTheory.Ideal.AssociatedPrime.Basic': (
      theorems: 24,
      definitions: 3,
    ),
    // None refused.
    'Mathlib.RingTheory.LocalProperties.Submodule': (
      theorems: 22,
      definitions: 0,
    ),
    // None refused. 11 before 0.162.0, without the division rings an `∃` binds.
    'Mathlib.RingTheory.SimpleModule.WedderburnArtin': (
      theorems: 22,
      definitions: 0,
    ),
    // 3 refused.
    'Mathlib.RingTheory.Spectrum.Prime.ChevalleyComplexity': (
      theorems: 9,
      definitions: 2,
    ),
    // None refused. 22 before 0.162.0.
    'Mathlib.RingTheory.Spectrum.Prime.RingHom': (theorems: 23, definitions: 0),
    // None refused.
    'Mathlib.RingTheory.Valuation.ValuationRing': (
      theorems: 29,
      definitions: 0,
    ),
  });
}
