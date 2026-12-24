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
    // 8 refused.
    'Mathlib.Algebra.Ring.Subring.Basic': (theorems: 151, definitions: 1),
    // 13 refused.
    'Mathlib.Algebra.Ring.Subsemiring.Basic': (theorems: 147, definitions: 2),
    // 9 refused.
    'Mathlib.Algebra.Ring.Hom.Defs': (theorems: 99, definitions: 1),
    // 28 refused, most of them through a subalgebra's subsemiring, whose
    // elements ProofLang's checker does not see as the subalgebra's.
    'Mathlib.Algebra.Algebra.Subalgebra.Basic': (theorems: 151, definitions: 1),
    // 5 refused.
    'Mathlib.Algebra.Algebra.Subalgebra.Lattice': (
      theorems: 128,
      definitions: 0,
    ),
    // 6 refused. `Algebra.ext` states which of two algebras each `•` is at.
    'Mathlib.Algebra.Algebra.Tower': (theorems: 54, definitions: 0),
    // 4 refused.
    'Mathlib.Algebra.Field.Basic': (theorems: 45, definitions: 0),
    // 2 refused.
    'Mathlib.Algebra.CharP.Defs': (theorems: 60, definitions: 1),
    // 9 refused.
    'Mathlib.Algebra.Polynomial.Basic': (theorems: 213, definitions: 8),
    // 5 refused.
    'Mathlib.Algebra.Polynomial.Eval.Defs': (theorems: 141, definitions: 8),
    // 1 refused.
    'Mathlib.Algebra.Polynomial.Degree.Defs': (theorems: 115, definitions: 2),
  });
}
