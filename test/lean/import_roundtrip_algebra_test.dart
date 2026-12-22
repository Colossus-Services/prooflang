// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the algebra and number modules
/// added since 0.129.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.Group.Defs': (theorems: 30, definitions: 4),
    'Mathlib.Algebra.Group.Basic': (theorems: 443, definitions: 0),
    // 6 refused: the `mk.sizeOf_spec` of its morphism structures (a numeral
    // at an instance built from the arguments).
    'Mathlib.Algebra.Group.Hom.Defs': (theorems: 264, definitions: 9),
    // 6 refused: `Even.mul_left`, `Even.mul_right` and 4 casts of naturals.
    'Mathlib.Algebra.Ring.Parity': (theorems: 105, definitions: 0),
    'Mathlib.Algebra.Order.Monoid.Unbundled.Basic': (
      theorems: 396,
      definitions: 2,
    ),
    'Mathlib.Algebra.Order.Group.Unbundled.Basic': (
      theorems: 277,
      definitions: 0,
    ),
    // 4 refused: `Nat.ModEq` itself, which the prelude provides, and 3
    // casts.
    'Mathlib.Data.Nat.ModEq': (theorems: 110, definitions: 0),
    'Mathlib.Data.Nat.Log': (theorems: 73, definitions: 2),
    // 5 refused: casts, and `Int.gcd_a_modEq`.
    'Mathlib.Data.Int.ModEq': (theorems: 86, definitions: 1),
  });
}
