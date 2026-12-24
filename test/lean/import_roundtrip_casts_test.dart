// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on numbers read in any
/// ring, on floors and on ordered fields, added in 0.136.0. Most of their
/// refusals are about a numeral that is a variable (`OfNat.ofNat n`). Those
/// on matrices are in `import_roundtrip_matrices_test.dart`: test files run
/// in parallel.
void main() {
  roundTripSuite(const {
    // 6 refused: such numerals (5), and `Nat.cast_id`, no cast to ProofLang.
    'Mathlib.Data.Nat.Cast.Basic': (theorems: 19, definitions: 0),
    'Mathlib.Data.Nat.Cast.Defs': (theorems: 19, definitions: 2),
    // 12 refused: such numerals (11), and `castOrderEmbedding_apply`.
    'Mathlib.Data.Nat.Cast.Order.Basic': (theorems: 14, definitions: 1),
    // 5 refused: such numerals (3), and `|x|` beside another instance (2).
    'Mathlib.Data.Nat.Cast.Order.Ring': (theorems: 7, definitions: 0),
    // 1 refused: `ext_int'`.
    'Mathlib.Data.Int.Cast.Lemmas': (theorems: 58, definitions: 2),
    'Mathlib.Data.Int.Cast.Basic': (theorems: 16, definitions: 0),
    // 12 refused, all such numerals.
    'Mathlib.Algebra.Order.Floor.Ring': (theorems: 162, definitions: 0),
    // 6 refused, all such numerals.
    'Mathlib.Algebra.Order.Floor.Semiring': (theorems: 78, definitions: 0),
    // None refused.
    'Mathlib.Algebra.Order.Field.Basic': (theorems: 148, definitions: 0),
    // None refused. 298 before 0.139.0, without `0`, `1` and `*` beside
    // another instance.
    'Mathlib.Algebra.Order.GroupWithZero.Basic': (
      theorems: 323,
      definitions: 0,
    ),
  });
}
