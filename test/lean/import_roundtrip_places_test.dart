// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on places and completions
/// of number fields, cyclotomic fields, modular forms, `L`-series and `p`-adic
/// integers, added in 0.152.0.
void main() {
  roundTripSuite(const {
    // 1 refused.
    'Mathlib.NumberTheory.LSeries.Dirichlet': (theorems: 49, definitions: 0),
    // 8 refused.
    'Mathlib.NumberTheory.ModularForms.QExpansion': (
      theorems: 83,
      definitions: 3,
    ),
    'Mathlib.NumberTheory.NumberField.Completion.FinitePlace': (
      theorems: 41,
      definitions: 3,
    ),
    // 6 refused. 1 before 0.153.0, without a place seen as the subtype it is.
    'Mathlib.NumberTheory.NumberField.Completion.InfinitePlace': (
      theorems: 50,
      definitions: 5,
    ),
    // 4 refused. 33 before 0.153.0, 34 before 0.157.0, 52 before 0.162.0.
    'Mathlib.NumberTheory.NumberField.Cyclotomic.Basic': (
      theorems: 57,
      definitions: 0,
    ),
    'Mathlib.NumberTheory.NumberField.InfinitePlace.Basic': (
      theorems: 69,
      definitions: 6,
    ),
    'Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings': (
      theorems: 40,
      definitions: 2,
    ),
    // 2 refused. 55 before 0.159.0.
    'Mathlib.NumberTheory.Padics.RingHoms': (theorems: 58, definitions: 2),
  });
}
