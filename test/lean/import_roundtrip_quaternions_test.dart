// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on quaternions, polynomials
/// in one and several variables, non-unital subalgebras, star homomorphisms,
/// derivations and skew monoid algebras, added in 0.151.0.
void main() {
  roundTripSuite(const {
    // 2 refused.
    'Mathlib.Algebra.Algebra.NonUnitalSubalgebra': (
      theorems: 156,
      definitions: 1,
    ),
    // 1 refused.
    'Mathlib.Algebra.EuclideanDomain.Basic': (theorems: 56, definitions: 0),
    // None refused. 45 before 0.162.0.
    'Mathlib.Algebra.Lie.Derivation.Basic': (theorems: 46, definitions: 2),
    'Mathlib.Algebra.MvPolynomial.Monad': (theorems: 47, definitions: 4),
    'Mathlib.Algebra.MvPolynomial.Rename': (theorems: 56, definitions: 2),
    // 1 refused.
    'Mathlib.Algebra.Polynomial.Bivariate': (theorems: 63, definitions: 0),
    'Mathlib.Algebra.Polynomial.EraseLead': (theorems: 52, definitions: 1),
    'Mathlib.Algebra.Polynomial.Module.Basic': (theorems: 64, definitions: 3),
    'Mathlib.Algebra.Polynomial.Reverse': (theorems: 52, definitions: 3),
    'Mathlib.Algebra.Polynomial.RingDivision': (theorems: 39, definitions: 2),
    'Mathlib.Algebra.QuadraticAlgebra.Discriminant': (
      theorems: 30,
      definitions: 1,
    ),
    // None refused. 290 before 0.162.0, without casts into it.
    'Mathlib.Algebra.Quaternion': (theorems: 304, definitions: 7),
    'Mathlib.Algebra.Ring.Commute': (theorems: 47, definitions: 0),
    'Mathlib.Algebra.Ring.Int.Parity': (theorems: 49, definitions: 0),
    // 5 refused.
    'Mathlib.Algebra.Ring.Subsemiring.Defs': (theorems: 67, definitions: 2),
    'Mathlib.Algebra.Ring.SumsOfSquares': (theorems: 26, definitions: 1),
    // 3 refused.
    'Mathlib.Algebra.SkewMonoidAlgebra.Basic': (theorems: 170, definitions: 5),
    // 4 refused.
    'Mathlib.Algebra.Star.NonUnitalSubalgebra': (theorems: 155, definitions: 0),
    // 2 refused. 53 before 0.162.0.
    'Mathlib.Algebra.Star.StarRingHom': (theorems: 54, definitions: 3),
  });
}
