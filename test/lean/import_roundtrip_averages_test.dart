// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the mean value theorem,
/// iterated derivatives, `p`-series, normed fields, angles, averages of
/// functions, dominated convergence, and Haar, probability and Radon–Nikodym
/// measures, added in 0.148.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Analysis.Calculus.Deriv.MeanValue': (theorems: 36, definitions: 0),
    'Mathlib.Analysis.Calculus.Deriv.Polynomial': (
      theorems: 26,
      definitions: 0,
    ),
    'Mathlib.Analysis.Calculus.FDeriv.Equiv': (theorems: 78, definitions: 0),
    'Mathlib.Analysis.Calculus.IteratedDeriv.Defs': (
      theorems: 48,
      definitions: 2,
    ),
    'Mathlib.Analysis.LocallyConvex.Bounded': (theorems: 60, definitions: 1),
    'Mathlib.Analysis.Normed.Field.Basic': (theorems: 58, definitions: 0),
    'Mathlib.Analysis.Normed.Group.AddTorsor': (theorems: 34, definitions: 1),
    'Mathlib.Analysis.Normed.Group.InfiniteSum': (theorems: 36, definitions: 0),
    'Mathlib.Analysis.Normed.Group.Real': (theorems: 57, definitions: 1),
    'Mathlib.Analysis.Normed.Operator.NormedSpace': (
      theorems: 48,
      definitions: 0,
    ),
    // None refused. 35 before 0.162.0.
    'Mathlib.Analysis.PSeries': (theorems: 36, definitions: 1),
    'Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine': (
      theorems: 71,
      definitions: 1,
    ),
    // None refused. 111 before 0.152.0.
    'Mathlib.MeasureTheory.Integral.Average': (theorems: 116, definitions: 0),
    'Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap': (
      theorems: 39,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Integral.DominatedConvergence': (
      theorems: 35,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym': (
      theorems: 65,
      definitions: 0,
    ),
    // None refused. 58 before 0.162.0.
    'Mathlib.MeasureTheory.Measure.Haar.Unique': (theorems: 67, definitions: 0),
    'Mathlib.MeasureTheory.Measure.Typeclasses.Probability': (
      theorems: 40,
      definitions: 0,
    ),
  });
}
