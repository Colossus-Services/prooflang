// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the Gamma function,
/// logarithms, powers and the unit circle, smooth and meromorphic functions,
/// derivatives along lines, convex hulls and extreme points, added in 0.149.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Analysis.Asymptotics.AsymptoticEquivalent': (
      theorems: 58,
      definitions: 10,
    ),
    // None refused. 151 before 0.151.0.
    'Mathlib.Analysis.Calculus.ContDiff.Defs': (theorems: 153, definitions: 2),
    'Mathlib.Analysis.Calculus.Deriv.Add': (theorems: 114, definitions: 0),
    'Mathlib.Analysis.Calculus.Deriv.Inv': (theorems: 40, definitions: 0),
    'Mathlib.Analysis.Calculus.Deriv.Slope': (theorems: 30, definitions: 0),
    // None refused. 56 before 0.151.0, 80 before 0.162.0.
    'Mathlib.Analysis.Calculus.FDeriv.Analytic': (theorems: 81, definitions: 0),
    'Mathlib.Analysis.Calculus.LineDeriv.Basic': (theorems: 81, definitions: 4),
    'Mathlib.Analysis.Calculus.TangentCone.Basic': (
      theorems: 38,
      definitions: 0,
    ),
    'Mathlib.Analysis.Complex.Circle': (theorems: 51, definitions: 1),
    // None refused. 25 before 0.159.0.
    'Mathlib.Analysis.Complex.UpperHalfPlane.Topology': (
      theorems: 27,
      definitions: 2,
    ),
    'Mathlib.Analysis.Convex.Extreme': (theorems: 38, definitions: 1),
    'Mathlib.Analysis.Convex.Hull': (theorems: 33, definitions: 0),
    'Mathlib.Analysis.Convex.Topology': (theorems: 60, definitions: 1),
    'Mathlib.Analysis.Meromorphic.Order': (theorems: 85, definitions: 0),
    // None refused. 64 before 0.153.0.
    'Mathlib.Analysis.SpecialFunctions.Complex.Circle': (
      theorems: 85,
      definitions: 3,
    ),
    'Mathlib.Analysis.SpecialFunctions.Gamma.Basic': (
      theorems: 31,
      definitions: 3,
    ),
    'Mathlib.Analysis.SpecialFunctions.ImproperIntegrals': (
      theorems: 42,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.Log.Deriv': (
      theorems: 38,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics': (
      theorems: 45,
      definitions: 0,
    ),
  });
}
