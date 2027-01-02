// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on Haar measures, contents,
/// outer and mutually singular measures, weak convergence, tilted measures,
/// conditional expectations, probability densities, kernels and their
/// disintegration, and infinite products, added in 0.155.0.
void main() {
  roundTripSuite(const {
    // None refused. 39 before 0.162.0.
    'Mathlib.MeasureTheory.Constructions.BorelSpace.Metric': (
      theorems: 41,
      definitions: 0,
    ),
    // 2 refused.
    'Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2': (
      theorems: 38,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.MeasureTheory.Function.L1Space.AEEqFun': (
      theorems: 37,
      definitions: 1,
    ),
    'Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp': (
      theorems: 57,
      definitions: 0,
    ),
    'Mathlib.MeasureTheory.Integral.SetToL1.SimpleFunc': (
      theorems: 39,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.MeasureTheory.Measure.Content': (theorems: 48, definitions: 3),
    'Mathlib.MeasureTheory.Measure.Haar.Basic': (theorems: 96, definitions: 10),
    'Mathlib.MeasureTheory.Measure.Map': (theorems: 43, definitions: 0),
    'Mathlib.MeasureTheory.Measure.MutuallySingular': (
      theorems: 36,
      definitions: 2,
    ),
    'Mathlib.MeasureTheory.Measure.OpenPos': (theorems: 39, definitions: 0),
    'Mathlib.MeasureTheory.Measure.Portmanteau': (theorems: 33, definitions: 0),
    'Mathlib.MeasureTheory.Measure.Tilted': (theorems: 35, definitions: 1),
    'Mathlib.MeasureTheory.Measure.TotalVariation.Defs': (
      theorems: 36,
      definitions: 1,
    ),
    // 2 refused.
    'Mathlib.MeasureTheory.OuterMeasure.OfFunction': (
      theorems: 41,
      definitions: 1,
    ),
    'Mathlib.MeasureTheory.OuterMeasure.Operations': (
      theorems: 43,
      definitions: 1,
    ),
    'Mathlib.Probability.Density': (theorems: 44, definitions: 1),
    // 1 refused.
    'Mathlib.Probability.Kernel.Defs': (theorems: 63, definitions: 2),
    'Mathlib.Probability.Kernel.Disintegration.CDFToKernel': (
      theorems: 58,
      definitions: 0,
    ),
    'Mathlib.Probability.Kernel.Disintegration.CondCDF': (
      theorems: 39,
      definitions: 3,
    ),
    'Mathlib.Probability.Kernel.IonescuTulcea.Traj': (
      theorems: 40,
      definitions: 2,
    ),
    'Mathlib.Probability.Moments.IntegrableExpMul': (
      theorems: 43,
      definitions: 1,
    ),
    'Mathlib.Probability.ProductMeasure': (theorems: 38, definitions: 1),
  });
}
