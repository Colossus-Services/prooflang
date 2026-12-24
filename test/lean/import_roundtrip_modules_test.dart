// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on linear maps and
/// equivalences, and on submodules, added in 0.137.0. Most of their refusals
/// are statements Lean reads by unfolding a coercion (`↑(g.comp f) x` as
/// `g (f x)`); arithmetic at an instance built from the arguments (`f + g` of
/// linear maps) was refused too before 0.139.0.
void main() {
  roundTripSuite(const {
    // 5 refused.
    'Mathlib.Algebra.Module.LinearMap.End': (theorems: 46, definitions: 0),
    // 2 refused.
    'Mathlib.Algebra.Module.LinearMap.Defs': (theorems: 128, definitions: 1),
    // 4 refused.
    'Mathlib.Algebra.Module.Equiv.Defs': (theorems: 101, definitions: 3),
    // 6 refused, 3 of them at `Sᵈᵐᵃ`, whose instances Lean does not see as
    // equal.
    'Mathlib.Algebra.Module.Equiv.Basic': (theorems: 118, definitions: 1),
    // None refused.
    'Mathlib.Algebra.Module.Submodule.Defs': (theorems: 57, definitions: 3),
    // None refused.
    'Mathlib.Algebra.Module.Submodule.Lattice': (theorems: 61, definitions: 1),
    // None refused.
    'Mathlib.Algebra.Module.Submodule.Ker': (theorems: 46, definitions: 1),
    // 3 refused.
    'Mathlib.Algebra.Module.Submodule.Map': (theorems: 111, definitions: 1),
    // 4 refused.
    'Mathlib.Algebra.Module.Submodule.LinearMap': (
      theorems: 32,
      definitions: 1,
    ),
    // 2 refused.
    'Mathlib.Algebra.Module.Submodule.Range': (theorems: 66, definitions: 3),
  });
}
