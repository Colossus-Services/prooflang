// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on laws and martingales,
/// product and finite measures, `Lᵖ` spaces and extended nonnegative reals,
/// added in 0.150.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Basic.ENNReal.Basic': (theorems: 174, definitions: 6),
    // 2 refused.
    'Mathlib.Basic.ENNReal.Inv': (theorems: 200, definitions: 0),
    'Mathlib.Basic.ENNReal.Operations': (theorems: 170, definitions: 0),
    'Mathlib.Basic.Real.ENatENNReal': (theorems: 28, definitions: 3),
    'Mathlib.MeasureTheory.Constructions.BorelSpace.Order': (
      theorems: 120,
      definitions: 0,
    ),
    // 2 refused.
    'Mathlib.MeasureTheory.Function.LpSpace.Basic': (
      theorems: 155,
      definitions: 0,
    ),
    // 13 refused.
    'Mathlib.MeasureTheory.Function.SimpleFuncDenseLp': (
      theorems: 70,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Group.Arithmetic': (theorems: 213, definitions: 0),
    // None refused. 105 before 0.159.0, 107 before 0.162.0.
    'Mathlib.MeasureTheory.MeasurableSpace.Embedding': (
      theorems: 109,
      definitions: 10,
    ),
    'Mathlib.MeasureTheory.Measure.ProbabilityMeasure': (
      theorems: 82,
      definitions: 1,
    ),
    'Mathlib.MeasureTheory.Measure.Prod': (theorems: 131, definitions: 4),
    'Mathlib.MeasureTheory.Measure.Typeclasses.Finite': (
      theorems: 97,
      definitions: 2,
    ),
    // None refused. 77 before 0.152.0, without a product of functions applied.
    'Mathlib.MeasureTheory.Measure.WithDensity': (theorems: 89, definitions: 0),
    'Mathlib.Probability.HasLaw': (theorems: 48, definitions: 0),
    'Mathlib.Probability.IdentDistrib': (theorems: 49, definitions: 0),
    'Mathlib.Probability.Kernel.Basic': (theorems: 49, definitions: 2),
    'Mathlib.Probability.Kernel.Composition.MapComap': (
      theorems: 120,
      definitions: 7,
    ),
    'Mathlib.Probability.Martingale.Basic': (theorems: 69, definitions: 3),
    'Mathlib.Topology.Algebra.InfiniteSum.ENNReal': (
      theorems: 107,
      definitions: 0,
    ),
    'Mathlib.Topology.Algebra.InfiniteSum.UniformOn': (
      theorems: 122,
      definitions: 16,
    ),
  });
}
