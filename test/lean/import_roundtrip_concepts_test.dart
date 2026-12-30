// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on formal concepts, Boolean
/// subalgebras, Heyting homomorphisms, images of intervals, products of
/// filters, closed unbounded sets, pre-sets, classes and von Neumann ordinals
/// of ZFC, added in 0.154.0.
void main() {
  roundTripSuite(const {
    // 2 refused.
    'Mathlib.Order.BooleanSubalgebra': (theorems: 103, definitions: 1),
    // 2 refused.
    'Mathlib.Order.Concept': (theorems: 130, definitions: 8),
    'Mathlib.Order.Filter.AtTopBot.Field': (theorems: 47, definitions: 0),
    'Mathlib.Order.Filter.NAry': (theorems: 51, definitions: 0),
    'Mathlib.Order.Filter.Pi': (theorems: 48, definitions: 1),
    'Mathlib.Order.Heyting.Hom': (theorems: 81, definitions: 0),
    'Mathlib.Order.Interval.Set.Fin': (theorems: 180, definitions: 0),
    'Mathlib.Order.Interval.Set.Image': (theorems: 118, definitions: 0),
    'Mathlib.SetTheory.Cardinal.Cofinality.Club': (
      theorems: 60,
      definitions: 1,
    ),
    // 4 refused.
    'Mathlib.SetTheory.ZFC.Class': (theorems: 75, definitions: 19),
    'Mathlib.SetTheory.ZFC.Ordinal': (theorems: 60, definitions: 1),
    // 4 refused.
    'Mathlib.SetTheory.ZFC.PSet': (theorems: 55, definitions: 6),
  });
}
