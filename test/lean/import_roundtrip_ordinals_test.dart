// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on ordinals, added in
/// 0.142.0, which states universe levels (`Ordinal.{u}`).
void main() {
  roundTripSuite(const {
    // 4 refused, which read back with another meaning. 195 before 0.151.0; 196
    // before 0.152.0, without `liftOnWellOrder`'s lemma, applied to an implicit
    // argument no explicit one follows; 197 before 0.159.0, without those at an
    // `inferInstance`, whose class cannot be named; 202 before 0.162.0.
    'Mathlib.SetTheory.Ordinal.Basic': (theorems: 204, definitions: 2),
    // 1 refused: `limitRecOn_succ`, which reads `succ o` as `o + 1`. 171 before
    // 0.159.0: `enum_succ_eq_top` is at such an `inferInstance`.
    'Mathlib.SetTheory.Ordinal.Arithmetic': (theorems: 172, definitions: 0),
    // None refused.
    'Mathlib.SetTheory.Ordinal.Exponential': (theorems: 80, definitions: 1),
    'Mathlib.SetTheory.Ordinal.FixedPoint': (theorems: 71, definitions: 3),
    'Mathlib.SetTheory.Ordinal.Principal': (theorems: 59, definitions: 1),
    'Mathlib.SetTheory.Ordinal.Family': (theorems: 42, definitions: 0),
    'Mathlib.SetTheory.Ordinal.Topology': (theorems: 15, definitions: 2),
  });
}
