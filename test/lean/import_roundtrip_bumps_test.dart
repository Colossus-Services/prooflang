// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on bump functions, bounds of
/// the exponential, the Phragmén–Lindelöf principle, orientations, seminorms of
/// a ring, matrices over a C⋆-algebra, Lie groups, Hölder triples and convex
/// sets, added in 0.159.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Analysis.CStarAlgebra.Matrix': (theorems: 23, definitions: 0),
    // 1 refused.
    'Mathlib.Analysis.Calculus.BumpFunction.Basic': (
      theorems: 36,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.Analysis.Calculus.Deriv.Pow': (theorems: 25, definitions: 0),
    // None refused.
    'Mathlib.Analysis.Complex.ExponentialBounds': (
      theorems: 23,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.Analysis.Complex.PhragmenLindelof': (theorems: 24, definitions: 0),
    // None refused.
    'Mathlib.Analysis.InnerProductSpace.Orientation': (
      theorems: 23,
      definitions: 1,
    ),
    // 3 refused. 53 before 0.162.0.
    'Mathlib.Analysis.Normed.Unbundled.RingSeminorm': (
      theorems: 54,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.Basic.ENNReal.Holder': (theorems: 27, definitions: 0),
    // None refused.
    'Mathlib.Geometry.Convex.Set': (theorems: 23, definitions: 1),
    // None refused.
    'Mathlib.Geometry.Manifold.Algebra.LieGroup': (
      theorems: 39,
      definitions: 0,
    ),
  });
}
