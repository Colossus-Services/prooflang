// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on projective spaces and
/// their subspaces, quotients of a module, modules over a principal ideal
/// domain, symmetric and tensor algebras, bases of a tensor product and the rank
/// of a Lie algebra, added in 0.159.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Algebra.Lie.Rank': (theorems: 23, definitions: 0),
    // None refused.
    'Mathlib.LinearAlgebra.FreeModule.PID': (theorems: 28, definitions: 2),
    // 1 refused.
    'Mathlib.LinearAlgebra.Projectivization.Basic': (
      theorems: 22,
      definitions: 6,
    ),
    // 1 refused.
    'Mathlib.LinearAlgebra.Projectivization.Subspace': (
      theorems: 28,
      definitions: 1,
    ),
    // 5 refused.
    'Mathlib.LinearAlgebra.Quotient.Defs': (theorems: 21, definitions: 0),
    // None refused.
    'Mathlib.LinearAlgebra.SymmetricAlgebra.Basic': (
      theorems: 24,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.LinearAlgebra.TensorAlgebra.Basic': (theorems: 24, definitions: 0),
    // None refused.
    'Mathlib.LinearAlgebra.TensorProduct.Basis': (theorems: 23, definitions: 0),
  });
}
