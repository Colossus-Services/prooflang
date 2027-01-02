// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on homeomorphisms, open
/// and closed sets, the compact-open topology, seminorms, normed groups and
/// rings, the continuous functional calculus, derivatives of products, the
/// exponential and the logarithm, and integrals (Cauchy's among them), added
/// in 0.147.0.
void main() {
  roundTripSuite(const {
    // None refused, but for the modules that say otherwise.
    // 2 refused. 92 before 0.148.0, 93 before 0.157.0, 96 before 0.162.0.
    'Mathlib.Topology.Homeomorph.Lemmas': (theorems: 97, definitions: 3),
    // 1 refused.
    'Mathlib.Topology.CompactOpen': (theorems: 71, definitions: 3),
    // None refused. 77 before 0.151.0, 78 before 0.158.0, 80 before 0.162.0.
    'Mathlib.Topology.Sets.Opens': (theorems: 81, definitions: 3),
    // 1 refused. 95 before 0.148.0.
    'Mathlib.Topology.Sets.Closeds': (theorems: 98, definitions: 6),
    'Mathlib.Topology.Algebra.ConstMulAction': (theorems: 158, definitions: 0),
    'Mathlib.Topology.Algebra.Module.FiniteDimension': (
      theorems: 69,
      definitions: 0,
    ),
    'Mathlib.Analysis.Normed.Group.Uniform': (theorems: 194, definitions: 0),
    'Mathlib.Analysis.Normed.Ring.Basic': (theorems: 132, definitions: 2),
    'Mathlib.Analysis.Normed.Operator.Bilinear': (theorems: 54, definitions: 0),
    // 1 refused. 97 before 0.159.0.
    'Mathlib.Analysis.LocallyConvex.WithSeminorms': (
      theorems: 99,
      definitions: 2,
    ),
    // None refused. 56 before 0.162.0.
    'Mathlib.Analysis.Convex.Combination': (theorems: 57, definitions: 1),
    // None refused. 80 before 0.148.0, when the class of the calculus read back
    // with another path to an instance.
    'Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order': (
      theorems: 91,
      definitions: 0,
    ),
    'Mathlib.Analysis.InnerProductSpace.Calculus': (
      theorems: 69,
      definitions: 0,
    ),
    // 8 refused.
    'Mathlib.Analysis.Calculus.FDeriv.Prod': (theorems: 102, definitions: 0),
    'Mathlib.Analysis.Calculus.Deriv.Mul': (theorems: 103, definitions: 0),
    'Mathlib.Analysis.Calculus.Deriv.Comp': (theorems: 60, definitions: 0),
    'Mathlib.Analysis.SpecialFunctions.ExpDeriv': (
      theorems: 69,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.Log.Basic': (
      theorems: 114,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.Pow.Continuity': (
      theorems: 58,
      definitions: 0,
    ),
    'Mathlib.Analysis.SpecialFunctions.Integrals.Basic': (
      theorems: 67,
      definitions: 0,
    ),
    'Mathlib.Analysis.Complex.CauchyIntegral': (theorems: 53, definitions: 0),
    // None refused. 64 before 0.152.0.
    'Mathlib.MeasureTheory.Integral.Prod': (theorems: 66, definitions: 0),
    // 1 refused.
    'Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar': (
      theorems: 57,
      definitions: 0,
    ),
  });
}
