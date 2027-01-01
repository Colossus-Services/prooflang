// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on fundamental domains,
/// classes of functions equal almost everywhere, vector measures, circle
/// averages, ergodic maps and periodic points, added in 0.152.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Dynamics.Ergodic.Ergodic': (theorems: 39, definitions: 0),
    'Mathlib.Dynamics.PeriodicPts.Defs': (theorems: 112, definitions: 5),
    // 7 refused.
    'Mathlib.MeasureTheory.Function.AEEqFun': (theorems: 117, definitions: 7),
    'Mathlib.MeasureTheory.Function.LpSpace.Indicator': (
      theorems: 39,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Function.SpecialFunctions.Basic': (
      theorems: 55,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Function.UniformIntegrable': (
      theorems: 64,
      definitions: 1,
    ),
    'Mathlib.MeasureTheory.Group.Action': (theorems: 76, definitions: 0),
    'Mathlib.MeasureTheory.Group.FundamentalDomain': (
      theorems: 155,
      definitions: 6,
    ),
    'Mathlib.MeasureTheory.Group.Prod': (theorems: 84, definitions: 0),
    'Mathlib.MeasureTheory.Integral.CircleAverage': (
      theorems: 33,
      definitions: 1,
    ),
    'Mathlib.MeasureTheory.Integral.SetToL1.Function': (
      theorems: 34,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan': (
      theorems: 54,
      definitions: 3,
    ),
    // 1 refused. 59 before 0.157.0.
    'Mathlib.MeasureTheory.VectorMeasure.Operations': (
      theorems: 60,
      definitions: 5,
    ),
    'Mathlib.MeasureTheory.VectorMeasure.SetIntegral': (
      theorems: 65,
      definitions: 0,
    ),
  });
}
