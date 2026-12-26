// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on derivatives,
/// convexity and the real functions, added in 0.141.0. Those on norms are in
/// `import_roundtrip_analysis_test.dart`: test files run in parallel.
void main() {
  roundTripSuite(const {
    'Mathlib.Analysis.Calculus.Deriv.Basic': (theorems: 191, definitions: 6),
    'Mathlib.Analysis.Calculus.FDeriv.Basic': (theorems: 156, definitions: 0),
    // 1 refused: `mem_convexAddSubmonoid`, at an instance Mathlib does not
    // register.
    'Mathlib.Analysis.Convex.Basic': (theorems: 102, definitions: 1),
    'Mathlib.Analysis.Convex.Function': (theorems: 144, definitions: 4),
    'Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic': (
      theorems: 292,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.Pow.Real': (
      theorems: 211,
      definitions: 1,
    ),
  });
}
