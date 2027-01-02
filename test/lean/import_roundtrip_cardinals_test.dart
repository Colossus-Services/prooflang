// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on cardinals, small types
/// and dimension, added in 0.142.0, which states universe levels
/// (`Cardinal.{u}`, `Small.{w, v}`).
void main() {
  roundTripSuite(const {
    // None refused, but for the modules that say otherwise.
    'Mathlib.SetTheory.Cardinal.Defs': (theorems: 84, definitions: 2),
    // None refused. 109 before 0.162.0, without `exists_wellFoundedLT` and `_GT`,
    // at an order an `∃` binds.
    'Mathlib.SetTheory.Cardinal.Order': (theorems: 111, definitions: 3),
    // None refused. 217 before 0.162.0, without `mk_eq_nat_iff_fintype`, at a
    // `Fintype` an `∃` binds.
    'Mathlib.SetTheory.Cardinal.Basic': (theorems: 218, definitions: 1),
    'Mathlib.SetTheory.Cardinal.Arithmetic': (theorems: 135, definitions: 0),
    'Mathlib.SetTheory.Cardinal.Aleph': (theorems: 200, definitions: 1),
    'Mathlib.SetTheory.Cardinal.Finite': (theorems: 83, definitions: 2),
    'Mathlib.SetTheory.Cardinal.NatCard': (theorems: 49, definitions: 1),
    'Mathlib.SetTheory.Cardinal.ENat': (theorems: 93, definitions: 0),
    'Mathlib.SetTheory.Cardinal.Regular': (theorems: 80, definitions: 0),
    'Mathlib.SetTheory.Cardinal.Continuum': (theorems: 34, definitions: 0),
    'Mathlib.SetTheory.Cardinal.ToNat': (theorems: 40, definitions: 0),
    'Mathlib.Logic.Small.Defs': (theorems: 18, definitions: 1),
    'Mathlib.Logic.Small.Basic': (theorems: 12, definitions: 0),
    'Mathlib.LinearAlgebra.Dimension.Basic': (theorems: 54, definitions: 1),
    'Mathlib.LinearAlgebra.Dimension.Finrank': (theorems: 16, definitions: 1),
    'Mathlib.LinearAlgebra.Dimension.Constructions': (
      theorems: 79,
      definitions: 1,
    ),
  });
}
