// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on asymptotics, bump
/// functions of integral one, bounds and derivatives of smooth functions,
/// derivatives of integer powers, tangent cones over ℝ, convex cones, exposed
/// points, normed actions and smooth scalar multiplication, added in 0.162.0.
void main() {
  roundTripSuite(const {
    // None refused in these ten.
    'Mathlib.Analysis.Asymptotics.SpecificAsymptotics': (
      theorems: 20,
      definitions: 0,
    ),
    'Mathlib.Analysis.Calculus.BumpFunction.Normed': (
      theorems: 20,
      definitions: 1,
    ),
    'Mathlib.Analysis.Calculus.ContDiff.Bounds': (theorems: 21, definitions: 0),
    'Mathlib.Analysis.Calculus.ContDiff.Deriv': (theorems: 20, definitions: 0),
    'Mathlib.Analysis.Calculus.Deriv.ZPow': (theorems: 21, definitions: 0),
    'Mathlib.Analysis.Calculus.TangentCone.Real': (
      theorems: 21,
      definitions: 0,
    ),
    'Mathlib.Analysis.Convex.Cone.Basic': (theorems: 24, definitions: 0),
    'Mathlib.Analysis.Convex.Exposed': (theorems: 21, definitions: 3),
    'Mathlib.Analysis.Normed.MulAction': (theorems: 36, definitions: 0),
    'Mathlib.Geometry.Manifold.Algebra.SMul': (theorems: 51, definitions: 0),
  });
}
