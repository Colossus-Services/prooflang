// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on bialgebras, products of
/// algebras, tensor powers, divided powers, étale and unramified algebras,
/// finitely generated modules, the support of a polynomial and associated
/// elements of a product, added in 0.162.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Algebra.Algebra.Pi': (theorems: 26, definitions: 2),
    // None refused.
    'Mathlib.Algebra.BigOperators.Associated': (theorems: 20, definitions: 0),
    // 17 refused.
    'Mathlib.Algebra.Category.CommBialgCat': (theorems: 23, definitions: 2),
    // 2 refused.
    'Mathlib.Algebra.Category.FGModuleCat.Basic': (
      theorems: 20,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.Algebra.Polynomial.Degree.Support': (theorems: 21, definitions: 0),
    // None refused.
    'Mathlib.LinearAlgebra.TensorPower.Basic': (theorems: 21, definitions: 1),
    // None refused.
    'Mathlib.RingTheory.Bialgebra.Convolution': (theorems: 19, definitions: 0),
    // 1 refused.
    'Mathlib.RingTheory.DividedPowers.RatAlgebra': (
      theorems: 21,
      definitions: 2,
    ),
    // 2 refused.
    'Mathlib.RingTheory.Etale.Basic': (theorems: 26, definitions: 1),
    // 3 refused.
    'Mathlib.RingTheory.Unramified.Basic': (theorems: 26, definitions: 0),
  });
}
