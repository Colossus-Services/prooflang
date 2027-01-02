// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on triangles in graphs and
/// the regularity lemma, second intersections with a sphere, bilinear forms,
/// Schur complements, matrices of a fixed determinant, primorials, quadratic
/// characters modulo 4 and 8, bounds of modular forms and approximations by
/// continued fractions, added in 0.160.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Algebra.ContinuedFractions.Computation.Approximations': (
      theorems: 21,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk': (
      theorems: 9,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.Combinatorics.SimpleGraph.Triangle.Basic': (
      theorems: 23,
      definitions: 3,
    ),
    // None refused.
    'Mathlib.Geometry.Euclidean.Sphere.SecondInter': (
      theorems: 22,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.LinearAlgebra.BilinearForm.Basic': (theorems: 25, definitions: 0),
    // None refused.
    'Mathlib.LinearAlgebra.Matrix.FixedDetMatrices': (
      theorems: 16,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.LinearAlgebra.Matrix.SchurComplement': (
      theorems: 22,
      definitions: 0,
    ),
    // 6 refused.
    'Mathlib.NumberTheory.LegendreSymbol.ZModChar': (
      theorems: 22,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.NumberTheory.ModularForms.Bounds': (theorems: 22, definitions: 0),
    // None refused.
    'Mathlib.NumberTheory.Primorial': (theorems: 22, definitions: 1),
  });
}
