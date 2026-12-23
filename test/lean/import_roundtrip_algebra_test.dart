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
    // 2 refused: `Even.mul_left` and `Even.mul_right`. 105 before 0.136.0,
    // without the casts of naturals.
    'Mathlib.Algebra.Ring.Parity': (theorems: 109, definitions: 0),
    'Mathlib.Algebra.Order.Monoid.Unbundled.Basic': (
      theorems: 396,
      definitions: 2,
    ),
    'Mathlib.Algebra.Order.Group.Unbundled.Basic': (
      theorems: 277,
      definitions: 0,
    ),
    // `Nat.ModEq` itself is the prelude's. 110 before 0.136.0: 3 casts.
    'Mathlib.Data.Nat.ModEq': (theorems: 113, definitions: 0),
    'Mathlib.Data.Nat.Log': (theorems: 73, definitions: 2),
    // None refused. 86 before 0.136.0, without its casts.
    'Mathlib.Data.Int.ModEq': (theorems: 91, definitions: 1),
  });
}
