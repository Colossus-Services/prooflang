// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on box integrals, orders
/// of analytic functions, orthogonal projections, Schwartz functions, vector
/// fields, complex arguments and the Mellin transform, added in 0.153.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Analysis.Analytic.ChangeOrigin': (theorems: 39, definitions: 0),
    'Mathlib.Analysis.Analytic.IsolatedZeros': (theorems: 30, definitions: 0),
    'Mathlib.Analysis.Analytic.Order': (theorems: 79, definitions: 1),
    'Mathlib.Analysis.Asymptotics.TVS': (theorems: 121, definitions: 1),
    'Mathlib.Analysis.BoxIntegral.Basic': (theorems: 66, definitions: 0),
    'Mathlib.Analysis.BoxIntegral.Box.Basic': (theorems: 66, definitions: 6),
    // 1 refused.
    'Mathlib.Analysis.BoxIntegral.Partition.Basic': (
      theorems: 104,
      definitions: 3,
    ),
    // 4 refused.
    'Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital': (
      theorems: 136,
      definitions: 0,
    ),
    'Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas': (
      theorems: 70,
      definitions: 0,
    ),
    'Mathlib.Analysis.Calculus.VectorField': (theorems: 74, definitions: 4),
    'Mathlib.Analysis.Complex.Norm': (theorems: 93, definitions: 4),
    'Mathlib.Analysis.Convex.Intrinsic': (theorems: 55, definitions: 3),
    'Mathlib.Analysis.Distribution.SchwartzSpace.Basic': (
      theorems: 98,
      definitions: 4,
    ),
    // 1 refused.
    'Mathlib.Analysis.InnerProductSpace.Orthogonal': (
      theorems: 88,
      definitions: 1,
    ),
    // None refused. 108 before 0.162.0.
    'Mathlib.Analysis.InnerProductSpace.Projection.Basic': (
      theorems: 110,
      definitions: 1,
    ),
    'Mathlib.Analysis.MellinTransform': (theorems: 28, definitions: 5),
    'Mathlib.Analysis.SpecialFunctions.Complex.Arg': (
      theorems: 104,
      definitions: 1,
    ),
    'Mathlib.Analysis.SpecialFunctions.Log.PosLog': (
      theorems: 31,
      definitions: 1,
    ),
  });
}
