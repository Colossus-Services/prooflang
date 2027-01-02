// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on Fermat numbers, primes in
/// an arithmetic progression, Eisenstein series, the regulator of a number field
/// and Mahler's basis, added in 0.159.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.NumberTheory.Fermat': (theorems: 24, definitions: 1),
    // None refused.
    'Mathlib.NumberTheory.LSeries.PrimesInAP': (theorems: 23, definitions: 0),
    // None refused.
    'Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion': (
      theorems: 20,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.NumberTheory.NumberField.Units.Regulator': (
      theorems: 23,
      definitions: 2,
    ),
    // 1 refused.
    'Mathlib.NumberTheory.Padics.MahlerBasis': (theorems: 20, definitions: 1),
  });
}
