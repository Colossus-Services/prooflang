// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the idempotent completion
/// of a category, triples of adjoint functors, Kan extensions as adjoints, exact
/// functors, simple objects, skeletons, elementary maps and types of a theory,
/// added in 0.162.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.CategoryTheory.Adjunction.Triple': (theorems: 33, definitions: 2),
    // 4 refused.
    'Mathlib.CategoryTheory.Functor.KanExtension.Adjunction': (
      theorems: 38,
      definitions: 3,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Idempotents.Karoubi': (
      theorems: 49,
      definitions: 1,
    ),
    // 17 refused.
    'Mathlib.CategoryTheory.Limits.ExactFunctor': (
      theorems: 24,
      definitions: 4,
    ),
    // None refused.
    'Mathlib.CategoryTheory.Simple': (theorems: 28, definitions: 0),
    // 9 refused.
    'Mathlib.CategoryTheory.Skeletal': (theorems: 39, definitions: 8),
    // 1 refused.
    'Mathlib.ModelTheory.ElementaryMaps': (theorems: 29, definitions: 1),
    // 11 refused.
    'Mathlib.ModelTheory.Types': (theorems: 20, definitions: 2),
  });
}
