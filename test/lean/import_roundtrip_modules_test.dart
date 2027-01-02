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
    // 4 refused.
    'Mathlib.Algebra.Module.LinearMap.End': (theorems: 47, definitions: 0),
    // None refused.
    'Mathlib.Algebra.Module.LinearMap.Defs': (theorems: 130, definitions: 4),
    // 4 refused.
    'Mathlib.Algebra.Module.Equiv.Defs': (theorems: 101, definitions: 3),
    // 3 refused, at `Sᵈᵐᵃ`, whose instances Lean does not see as equal.
    'Mathlib.Algebra.Module.Equiv.Basic': (theorems: 121, definitions: 1),
    // None refused.
    'Mathlib.Algebra.Module.Submodule.Defs': (theorems: 57, definitions: 3),
    // None refused.
    'Mathlib.Algebra.Module.Submodule.Lattice': (theorems: 61, definitions: 1),
    // None refused.
    'Mathlib.Algebra.Module.Submodule.Ker': (theorems: 46, definitions: 1),
    // 1 refused.
    'Mathlib.Algebra.Module.Submodule.Map': (theorems: 113, definitions: 2),
    // 1 refused. 34 before 0.159.0.
    'Mathlib.Algebra.Module.Submodule.LinearMap': (
      theorems: 35,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.Algebra.Module.Submodule.Range': (theorems: 68, definitions: 3),
  });
}
