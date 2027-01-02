// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on monoid algebras, Lie
/// algebras, spectra, subfields, self-adjoint elements, split and separable
/// polynomials, perfect fields and localized modules, added in 0.149.0.
void main() {
  roundTripSuite(const {
    // None refused. 54 before 0.162.0.
    'Mathlib.Algebra.Algebra.NonUnitalHom': (theorems: 55, definitions: 4),
    // 1 refused.
    'Mathlib.Algebra.Algebra.Spectrum.Basic': (theorems: 66, definitions: 3),
    'Mathlib.Algebra.Algebra.Spectrum.Quasispectrum': (
      theorems: 87,
      definitions: 0,
    ),
    'Mathlib.Algebra.DirectSum.Decomposition': (theorems: 33, definitions: 2),
    'Mathlib.Algebra.Field.Subfield.Basic': (theorems: 83, definitions: 1),
    // 2 refused.
    'Mathlib.Algebra.Field.Subfield.Defs': (theorems: 52, definitions: 1),
    // 1 refused. 157 before 0.162.0.
    'Mathlib.Algebra.Lie.Basic': (theorems: 158, definitions: 6),
    'Mathlib.Algebra.Module.LocalizedModule.Basic': (
      theorems: 131,
      definitions: 2,
    ),
    // None refused. 261 before 0.162.0, without casts into it.
    'Mathlib.Algebra.MonoidAlgebra.Defs': (theorems: 271, definitions: 17),
    // 14 refused.
    'Mathlib.Algebra.MonoidAlgebra.Module': (theorems: 69, definitions: 6),
    'Mathlib.Algebra.MvPolynomial.Variables': (theorems: 37, definitions: 1),
    'Mathlib.Algebra.Polynomial.Degree.Lemmas': (theorems: 67, definitions: 0),
    'Mathlib.Algebra.Polynomial.Splits': (theorems: 108, definitions: 2),
    'Mathlib.Algebra.Star.SelfAdjoint': (theorems: 102, definitions: 0),
    'Mathlib.FieldTheory.Minpoly.Field': (theorems: 33, definitions: 1),
    'Mathlib.FieldTheory.Perfect': (theorems: 76, definitions: 0),
    'Mathlib.FieldTheory.RatFunc.AsPolynomial': (theorems: 42, definitions: 3),
    'Mathlib.FieldTheory.Separable': (theorems: 89, definitions: 2),
  });
}
