// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on pointwise algebra,
/// added in 0.139.0: the product, sum and inverse of whole sets, finite
/// sets and subobjects. Mathlib's instances of them hold only in its
/// `Pointwise` scope, so each operator states its own (`HMulHMul{instHMul{
/// SetMul}}(s, t)`); before, they were refused.
void main() {
  roundTripSuite(const {
    // None refused in these two; 278 were in the first before 0.139.0.
    'Mathlib.Algebra.Group.Pointwise.Set.Basic': (
      theorems: 340,
      definitions: 0,
    ),
    'Mathlib.Algebra.Group.Pointwise.Set.Scalar': (
      theorems: 140,
      definitions: 0,
    ),
    // 1 refused, `Finset.preimage_inv`.
    'Mathlib.Algebra.Group.Pointwise.Finset.Basic': (
      theorems: 438,
      definitions: 0,
    ),
    // None refused in these two.
    'Mathlib.Algebra.Group.Action.Pointwise.Set.Basic': (
      theorems: 124,
      definitions: 0,
    ),
    'Mathlib.Algebra.Group.Submonoid.Pointwise': (theorems: 73, definitions: 0),
    // 2 refused. 122 before 0.140.0, without the forms of
    // `Subgroup.closure_induction`.
    'Mathlib.Algebra.Group.Subgroup.Pointwise': (theorems: 128, definitions: 0),
    // None refused in these four.
    'Mathlib.Algebra.Order.Group.Pointwise.Bounds': (
      theorems: 50,
      definitions: 0,
    ),
    'Mathlib.Algebra.Order.Group.Pointwise.Interval': (
      theorems: 250,
      definitions: 0,
    ),
    'Mathlib.Algebra.Module.Submodule.Pointwise': (
      theorems: 46,
      definitions: 0,
    ),
    'Mathlib.Algebra.Module.Submodule.Bilinear': (theorems: 21, definitions: 0),
    // 2 refused: induction on a proof of `x ∈ M ^ n`.
    'Mathlib.Algebra.Algebra.Operations': (theorems: 118, definitions: 1),
  });
}
