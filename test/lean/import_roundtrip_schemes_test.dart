// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on prime spectra, cotangent
/// spaces, Krull dimension, regular sequences, flat ring homomorphisms and
/// star algebras, added in 0.150.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.Algebra.Unitization': (theorems: 116, definitions: 3),
    // 1 refused.
    'Mathlib.Algebra.Module.LocalizedModule.Submodule': (
      theorems: 33,
      definitions: 0,
    ),
    // 8 refused.
    'Mathlib.Algebra.Star.StarAlgHom': (theorems: 143, definitions: 3),
    // 5 refused.
    'Mathlib.Algebra.Star.Subalgebra': (theorems: 131, definitions: 1),
    'Mathlib.RingTheory.Coalgebra.Equiv': (theorems: 48, definitions: 2),
    // 12 refused.
    'Mathlib.RingTheory.Extension.Cotangent.Basic': (
      theorems: 32,
      definitions: 2,
    ),
    // None refused. 31 before 0.152.0, 32 before 0.162.0.
    'Mathlib.RingTheory.FinitePresentation': (theorems: 33, definitions: 2),
    // None refused. 66 before 0.151.0.
    'Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal': (
      theorems: 71,
      definitions: 1,
    ),
    'Mathlib.RingTheory.Ideal.Colon': (theorems: 28, definitions: 0),
    // 21 refused.
    'Mathlib.RingTheory.Ideal.Cotangent': (theorems: 24, definitions: 0),
    'Mathlib.RingTheory.Ideal.Norm.AbsNorm': (theorems: 65, definitions: 1),
    'Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic': (
      theorems: 33,
      definitions: 0,
    ),
    'Mathlib.RingTheory.KrullDimension.Basic': (theorems: 33, definitions: 1),
    // 1 refused.
    'Mathlib.RingTheory.Regular.RegularSequence': (
      theorems: 48,
      definitions: 0,
    ),
    'Mathlib.RingTheory.RingHom.Flat': (theorems: 25, definitions: 1),
    // None refused. 64 before 0.159.0.
    'Mathlib.RingTheory.Spectrum.Prime.Basic': (theorems: 65, definitions: 2),
    'Mathlib.RingTheory.Support': (theorems: 27, definitions: 0),
  });
}
