// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on the Jacobson radical,
/// two-sided ideals, roots of unity, adjoined roots, Picard groups, Kähler
/// differentials, coalgebras, weighted homogeneous polynomials and topologies
/// on power series, added in 0.153.0.
void main() {
  roundTripSuite(const {
    'Mathlib.RingTheory.Bialgebra.TensorProduct': (
      theorems: 34,
      definitions: 0,
    ),
    'Mathlib.RingTheory.Coalgebra.Hom': (theorems: 60, definitions: 1),
    'Mathlib.RingTheory.IntegralClosure.IntegralRestrict': (
      theorems: 37,
      definitions: 1,
    ),
    // 4 refused.
    'Mathlib.RingTheory.IsAdjoinRoot': (theorems: 94, definitions: 4),
    'Mathlib.RingTheory.Jacobson.Radical': (theorems: 27, definitions: 1),
    // 6 refused.
    'Mathlib.RingTheory.Kaehler.JacobiZariski': (theorems: 26, definitions: 1),
    // 1 refused.
    'Mathlib.RingTheory.Localization.Ideal': (theorems: 28, definitions: 0),
    // 2 refused.
    'Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous': (
      theorems: 60,
      definitions: 3,
    ),
    'Mathlib.RingTheory.MvPowerSeries.PiTopology': (
      theorems: 25,
      definitions: 0,
    ),
    // None refused. 40 before 0.162.0.
    'Mathlib.RingTheory.NonUnitalSubsemiring.Defs': (
      theorems: 41,
      definitions: 0,
    ),
    // 4 refused. 64 before 0.154.0.
    'Mathlib.RingTheory.PicardGroup': (theorems: 70, definitions: 2),
    'Mathlib.RingTheory.PowerSeries.PiTopology': (theorems: 22, definitions: 0),
    'Mathlib.RingTheory.RootsOfUnity.Basic': (theorems: 30, definitions: 0),
    'Mathlib.RingTheory.TwoSidedIdeal.Basic': (theorems: 38, definitions: 2),
    // 1 refused.
    'Mathlib.RingTheory.ZariskisMainTheorem': (theorems: 22, definitions: 1),
  });
}
