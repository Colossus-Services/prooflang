// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the coefficients,
/// division and roots of polynomials, and on `ZMod`, `Fin`, tuples and the
/// extended naturals, added in 0.139.0. Those that define polynomials are
/// in `import_roundtrip_rings_test.dart`: test files run in parallel.
void main() {
  roundTripSuite(const {
    // None refused in these two.
    'Mathlib.Algebra.Polynomial.Coeff': (theorems: 62, definitions: 0),
    'Mathlib.Algebra.Polynomial.Eval.Coeff': (theorems: 31, definitions: 0),
    // 1 refused.
    'Mathlib.Algebra.Polynomial.AlgebraMap': (theorems: 126, definitions: 2),
    // None refused in these four.
    'Mathlib.Algebra.Polynomial.Monic': (theorems: 76, definitions: 0),
    'Mathlib.Algebra.Polynomial.Div': (theorems: 93, definitions: 3),
    'Mathlib.Algebra.Polynomial.Roots': (theorems: 158, definitions: 3),
    'Mathlib.Data.ZMod.Basic': (theorems: 191, definitions: 0),
    // 2 refused.
    'Mathlib.Data.Fin.Basic': (theorems: 82, definitions: 1),
    // 17 refused, most of them dependent tuples at another spelling of
    // their type; 38 before 0.147.0, 21 before 0.148.0. `insertNth_rev` has its
    // constant family written out.
    'Mathlib.Data.Fin.Tuple.Basic': (theorems: 171, definitions: 8),
    // 6 refused. 104 before 0.140.0, without a numeral that is a variable.
    'Mathlib.Data.ENat.Basic': (theorems: 110, definitions: 2),
  });
}
