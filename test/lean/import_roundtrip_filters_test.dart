// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on filters, added in
/// 0.133.0.
void main() {
  roundTripSuite(const {
    // `Filter.monad` is an extern, not a definition, as `Filter.lawfulMonad`
    // gives it as an instance. 196 before 0.135.0:
    // `image_coe_mem_of_mem_comap`, membership at an instance its
    // collection's type fixes.
    'Mathlib.Order.Filter.Map': (theorems: 197, definitions: 0),
    'Mathlib.Order.Filter.Tendsto': (theorems: 68, definitions: 0),
    // 130 before 0.151.0, without the members of a `FilterBasis`.
    'Mathlib.Order.Filter.Bases.Basic': (theorems: 135, definitions: 1),
    // 82 before 0.134.0: `atTop` and `atBot` at an interval as a type, and
    // `atTop` alone, whose type was not written.
    'Mathlib.Order.Filter.AtTopBot.Basic': (theorems: 92, definitions: 0),
    'Mathlib.Order.Filter.Prod': (theorems: 100, definitions: 0),
  });
}
