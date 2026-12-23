// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on spans, bases, linear
/// independence, products and quotients of modules, added in 0.137.0.
void main() {
  roundTripSuite(const {
    // 6 refused.
    'Mathlib.LinearAlgebra.Span.Defs': (theorems: 98, definitions: 2),
    // 5 refused.
    'Mathlib.LinearAlgebra.Span.Basic': (theorems: 123, definitions: 0),
    // 11 refused.
    'Mathlib.LinearAlgebra.Pi': (theorems: 66, definitions: 2),
    // 1 refused.
    'Mathlib.LinearAlgebra.Prod': (theorems: 138, definitions: 4),
    // 5 refused.
    'Mathlib.LinearAlgebra.Quotient.Basic': (theorems: 43, definitions: 0),
    // None refused.
    'Mathlib.LinearAlgebra.Basis.Defs': (theorems: 84, definitions: 1),
    // 2 refused.
    'Mathlib.LinearAlgebra.LinearIndependent.Defs': (
      theorems: 106,
      definitions: 4,
    ),
    // 3 refused.
    'Mathlib.LinearAlgebra.LinearIndependent.Basic': (
      theorems: 50,
      definitions: 0,
    ),
  });
}
