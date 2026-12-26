// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on numbers read in any
/// ring, on floors and on ordered fields, added in 0.136.0. Before 0.140.0 a
/// numeral that is a variable (`OfNat.ofNat n`) was refused, 39 theorems of
/// these. Those on matrices are in `import_roundtrip_matrices_test.dart`: test
/// files run in parallel.
void main() {
  roundTripSuite(const {
    // 1 refused: `Nat.cast_id`, no cast to ProofLang.
    'Mathlib.Data.Nat.Cast.Basic': (theorems: 24, definitions: 0),
    'Mathlib.Data.Nat.Cast.Defs': (theorems: 20, definitions: 2),
    // 1 refused: `castOrderEmbedding_apply`.
    'Mathlib.Data.Nat.Cast.Order.Basic': (theorems: 25, definitions: 1),
    // None refused. 10 before 0.141.0: `|x|` beside another instance.
    'Mathlib.Data.Nat.Cast.Order.Ring': (theorems: 12, definitions: 0),
    // 1 refused: `ext_int'`.
    'Mathlib.Data.Int.Cast.Lemmas': (theorems: 58, definitions: 2),
    // None refused in these four.
    'Mathlib.Data.Int.Cast.Basic': (theorems: 17, definitions: 0),
    'Mathlib.Algebra.Order.Floor.Ring': (theorems: 174, definitions: 0),
    'Mathlib.Algebra.Order.Floor.Semiring': (theorems: 84, definitions: 0),
    'Mathlib.Algebra.Order.Field.Basic': (theorems: 148, definitions: 0),
    // None refused. 298 before 0.139.0, without `0`, `1` and `*` beside
    // another instance.
    'Mathlib.Algebra.Order.GroupWithZero.Basic': (
      theorems: 323,
      definitions: 0,
    ),
  });
}
