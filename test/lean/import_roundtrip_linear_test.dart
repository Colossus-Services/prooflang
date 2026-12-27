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
    // None refused in these two. 100 and 127 before 0.140.0, without
    // `Submodule.span_induction` and the like.
    'Mathlib.LinearAlgebra.Span.Defs': (theorems: 104, definitions: 2),
    'Mathlib.LinearAlgebra.Span.Basic': (theorems: 128, definitions: 0),
    // 7 refused, most of them about tuples (`Fin.consLinearEquiv`).
    'Mathlib.LinearAlgebra.Pi': (theorems: 69, definitions: 2),
    // 1 refused.
    'Mathlib.LinearAlgebra.Prod': (theorems: 138, definitions: 4),
    // 1 refused.
    'Mathlib.LinearAlgebra.Quotient.Basic': (theorems: 47, definitions: 0),
    // None refused in these two.
    'Mathlib.LinearAlgebra.Basis.Defs': (theorems: 84, definitions: 1),
    'Mathlib.LinearAlgebra.LinearIndependent.Defs': (
      theorems: 108,
      definitions: 4,
    ),
    // 2 refused.
    'Mathlib.LinearAlgebra.LinearIndependent.Basic': (
      theorems: 51,
      definitions: 0,
    ),
  });
}
