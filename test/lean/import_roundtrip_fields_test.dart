// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on number theory,
/// fields, finite groups and linear algebra added in 0.143.0.
void main() {
  roundTripSuite(const {
    // None refused, but for the modules that say otherwise: what these
    // refuse reads back with another meaning.
    'Mathlib.NumberTheory.ArithmeticFunction.Defs': (
      theorems: 55,
      definitions: 5,
    ),
    // None refused. 28 before 0.157.0.
    'Mathlib.NumberTheory.LegendreSymbol.Basic': (theorems: 29, definitions: 1),
    'Mathlib.NumberTheory.Padics.PadicVal.Basic': (
      theorems: 125,
      definitions: 2,
    ),
    // 9 refused.
    'Mathlib.FieldTheory.IntermediateField.Basic': (
      theorems: 129,
      definitions: 0,
    ),
    'Mathlib.FieldTheory.Minpoly.Basic': (theorems: 27, definitions: 0),
    // None refused. 78 before 0.157.0.
    'Mathlib.FieldTheory.Finite.Basic': (theorems: 81, definitions: 1),
    'Mathlib.GroupTheory.Sylow': (theorems: 89, definitions: 3),
    // 2 refused.
    'Mathlib.GroupTheory.Perm.Cycle.Basic': (theorems: 133, definitions: 6),
    'Mathlib.GroupTheory.SpecificGroups.Cyclic': (
      theorems: 128,
      definitions: 1,
    ),
    // 1 refused. 99 before 0.148.0.
    'Mathlib.LinearAlgebra.Eigenspace.Basic': (theorems: 102, definitions: 5),
    'Mathlib.LinearAlgebra.Dual.Basis': (theorems: 42, definitions: 1),
    // 1 refused.
    'Mathlib.LinearAlgebra.TensorProduct.Basic': (theorems: 42, definitions: 1),
  });
}
