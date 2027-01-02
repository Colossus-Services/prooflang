// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on C⋆-algebras, spectra
/// and projections in inner product spaces, seminorms, products of normed
/// spaces and convexity, added in 0.151.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Analysis.CStarAlgebra.Basic': (theorems: 51, definitions: 0),
    // 2 refused.
    'Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity': (
      theorems: 63,
      definitions: 0,
    ),
    // 4 refused. 25 before 0.162.0.
    'Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique': (
      theorems: 26,
      definitions: 1,
    ),
    'Mathlib.Analysis.Convex.Gauge': (theorems: 80, definitions: 2),
    'Mathlib.Analysis.Convex.Side': (theorems: 148, definitions: 4),
    'Mathlib.Analysis.InnerProductSpace.Projection.Submodule': (
      theorems: 27,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.Analysis.InnerProductSpace.Spectrum': (
      theorems: 31,
      definitions: 0,
    ),
    'Mathlib.Analysis.Normed.Lp.ProdLp': (theorems: 145, definitions: 4),
    'Mathlib.Analysis.Normed.Module.Seminorm.Basic': (
      theorems: 158,
      definitions: 4,
    ),
    'Mathlib.Analysis.Normed.Operator.Basic': (theorems: 61, definitions: 0),
    'Mathlib.Analysis.Real.Cardinality': (theorems: 27, definitions: 2),
    'Mathlib.Basic.Real.ConjExponents': (theorems: 146, definitions: 3),
  });
}
