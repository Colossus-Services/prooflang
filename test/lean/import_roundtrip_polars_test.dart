// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on Gelfand duality, slopes
/// and derivatives, polars, Schauder bases, continuous inverses, periodic
/// functions, joins of convex sets, Schwartz functions, the spectrum of a
/// matrix, quaternions, the extended logarithm and smooth transitions, added in
/// 0.156.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Analysis.Asymptotics.Prod': (theorems: 31, definitions: 0),
    // 1 refused.
    'Mathlib.Analysis.CStarAlgebra.GelfandDuality': (
      theorems: 40,
      definitions: 0,
    ),
    // None refused. 24 before 0.157.0.
    'Mathlib.Analysis.CStarAlgebra.Module.Synonym': (
      theorems: 38,
      definitions: 1,
    ),
    'Mathlib.Analysis.Calculus.DSlope': (theorems: 32, definitions: 1),
    'Mathlib.Analysis.Calculus.DifferentialForm.Basic': (
      theorems: 29,
      definitions: 0,
    ),
    'Mathlib.Analysis.Calculus.FDeriv.Pow': (theorems: 39, definitions: 0),
    'Mathlib.Analysis.Complex.Periodic': (theorems: 30, definitions: 3),
    'Mathlib.Analysis.Convex.Join': (theorems: 31, definitions: 1),
    'Mathlib.Analysis.Distribution.SchwartzSpace.Deriv': (
      theorems: 29,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.Analysis.LocallyConvex.Polar': (theorems: 32, definitions: 0),
    // 2 refused.
    'Mathlib.Analysis.Matrix.Spectrum': (theorems: 27, definitions: 0),
    // 2 refused.
    'Mathlib.Analysis.Normed.Module.Bases': (theorems: 54, definitions: 2),
    'Mathlib.Analysis.Normed.Module.ContinuousInverse': (
      theorems: 33,
      definitions: 4,
    ),
    'Mathlib.Analysis.Normed.Unbundled.SmoothingSeminorm': (
      theorems: 18,
      definitions: 0,
    ),
    // None refused. 22 before 0.162.0, without what `Quaternion` is defined as.
    'Mathlib.Analysis.Quaternion': (theorems: 33, definitions: 1),
    'Mathlib.Analysis.SpecialFunctions.Arcosh': (theorems: 30, definitions: 2),
    'Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog': (
      theorems: 31,
      definitions: 1,
    ),
    'Mathlib.Analysis.SpecialFunctions.SmoothTransition': (
      theorems: 30,
      definitions: 2,
    ),
  });
}
