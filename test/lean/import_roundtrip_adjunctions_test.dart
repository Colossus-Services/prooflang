// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on fields with elements
/// adjoined, normal and separable closures, linearly disjoint extensions,
/// cyclotomic extensions, ramified places, units of number fields, modular
/// forms and cusps, added in 0.153.0.
void main() {
  roundTripSuite(const {
    'Mathlib.FieldTheory.Extension': (theorems: 29, definitions: 1),
    // 3 refused.
    'Mathlib.FieldTheory.IntermediateField.Adjoin.Defs': (
      theorems: 116,
      definitions: 3,
    ),
    // 6 refused. 61 before 0.162.0.
    'Mathlib.FieldTheory.LinearDisjoint': (theorems: 62, definitions: 0),
    'Mathlib.FieldTheory.Normal.Closure': (theorems: 33, definitions: 0),
    'Mathlib.FieldTheory.SeparableClosure': (theorems: 56, definitions: 0),
    'Mathlib.FieldTheory.SeparableDegree': (theorems: 77, definitions: 1),
    'Mathlib.NumberTheory.Cyclotomic.Basic': (theorems: 64, definitions: 0),
    // None refused. 43 before 0.162.0.
    'Mathlib.NumberTheory.LSeries.AbstractFuncEq': (
      theorems: 44,
      definitions: 4,
    ),
    // 3 refused.
    'Mathlib.NumberTheory.ModularForms.Basic': (theorems: 77, definitions: 2),
    // 3 refused.
    'Mathlib.NumberTheory.ModularForms.Cusps': (theorems: 61, definitions: 6),
    'Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula': (
      theorems: 23,
      definitions: 0,
    ),
    'Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification': (
      theorems: 101,
      definitions: 5,
    ),
    'Mathlib.NumberTheory.NumberField.Units.DirichletTheorem': (
      theorems: 28,
      definitions: 4,
    ),
    'Mathlib.NumberTheory.PrimeCounting': (theorems: 53, definitions: 4),
  });
}
