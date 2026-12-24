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
    // 3 refused.
    'Mathlib.Algebra.Polynomial.Coeff': (theorems: 59, definitions: 0),
    // None refused.
    'Mathlib.Algebra.Polynomial.Eval.Coeff': (theorems: 31, definitions: 0),
    // 3 refused.
    'Mathlib.Algebra.Polynomial.AlgebraMap': (theorems: 125, definitions: 2),
    // None refused in these two.
    'Mathlib.Algebra.Polynomial.Monic': (theorems: 76, definitions: 0),
    'Mathlib.Algebra.Polynomial.Div': (theorems: 93, definitions: 2),
    // 1 refused.
    'Mathlib.Algebra.Polynomial.Roots': (theorems: 157, definitions: 3),
    // 2 refused, about a numeral that is a variable.
    'Mathlib.Data.ZMod.Basic': (theorems: 189, definitions: 0),
    // 4 refused.
    'Mathlib.Data.Fin.Basic': (theorems: 80, definitions: 1),
    // 46 refused, most of them dependent tuples at another spelling of
    // their type. `insertNth_rev` has its constant family written out.
    'Mathlib.Data.Fin.Tuple.Basic': (theorems: 145, definitions: 7),
    // 12 refused, 8 of them about a numeral that is a variable.
    'Mathlib.Data.ENat.Basic': (theorems: 104, definitions: 2),
  });
}
