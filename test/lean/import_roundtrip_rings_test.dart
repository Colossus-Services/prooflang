// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on subrings,
/// subalgebras, towers of algebras, polynomials, fields and the
/// characteristic of a ring, added in 0.138.0.
void main() {
  roundTripSuite(const {
    // 6 refused.
    'Mathlib.Algebra.Ring.Subring.Basic': (theorems: 153, definitions: 2),
    // 11 refused.
    'Mathlib.Algebra.Ring.Subsemiring.Basic': (theorems: 149, definitions: 3),
    // 5 refused. 99 before 0.144.0.
    'Mathlib.Algebra.Ring.Hom.Defs': (theorems: 103, definitions: 1),
    // 17 refused, most of them through a subalgebra's subsemiring, whose
    // elements ProofLang's checker does not see as the subalgebra's.
    'Mathlib.Algebra.Algebra.Subalgebra.Basic': (theorems: 162, definitions: 1),
    // 2 refused.
    'Mathlib.Algebra.Algebra.Subalgebra.Lattice': (
      theorems: 131,
      definitions: 0,
    ),
    // 4 refused. `Algebra.ext` states which of two algebras each `•` is at.
    'Mathlib.Algebra.Algebra.Tower': (theorems: 56, definitions: 0),
    // 4 refused.
    'Mathlib.Algebra.Field.Basic': (theorems: 45, definitions: 0),
    // None refused.
    'Mathlib.Algebra.CharP.Defs': (theorems: 62, definitions: 1),
    // 4 refused.
    'Mathlib.Algebra.Polynomial.Basic': (theorems: 218, definitions: 8),
    // None refused in these two. 141 and 115 before 0.140.0, without a
    // numeral that is a variable.
    'Mathlib.Algebra.Polynomial.Eval.Defs': (theorems: 146, definitions: 10),
    'Mathlib.Algebra.Polynomial.Degree.Defs': (theorems: 116, definitions: 2),
  });
}
