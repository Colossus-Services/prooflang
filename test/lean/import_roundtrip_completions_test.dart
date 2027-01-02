// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on perfections, the
/// different of a Dedekind domain, fractional ideals, algebraic independence,
/// homogeneous localizations, Hahn series, restricted power series, cyclotomic
/// polynomials, isotypic modules, continuous representations and the
/// functoriality of group homology, added in 0.154.0.
void main() {
  roundTripSuite(const {
    // 2 refused.
    'Mathlib.RepresentationTheory.Continuous.Basic': (
      theorems: 100,
      definitions: 0,
    ),
    // 15 refused. 47 before 0.157.0, 110 before 0.159.0.
    'Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality': (
      theorems: 112,
      definitions: 0,
    ),
    'Mathlib.RingTheory.AlgebraicIndependent.Basic': (
      theorems: 61,
      definitions: 2,
    ),
    'Mathlib.RingTheory.DedekindDomain.Different': (
      theorems: 60,
      definitions: 0,
    ),
    // 4 refused.
    'Mathlib.RingTheory.FractionalIdeal.Basic': (theorems: 90, definitions: 1),
    // 9 refused.
    'Mathlib.RingTheory.FractionalIdeal.Operations': (
      theorems: 113,
      definitions: 1,
    ),
    // 16 refused.
    'Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization': (
      theorems: 76,
      definitions: 4,
    ),
    'Mathlib.RingTheory.HahnSeries.Addition': (theorems: 63, definitions: 1),
    // 2 refused.
    'Mathlib.RingTheory.HahnSeries.Basic': (theorems: 90, definitions: 2),
    // 2 refused. 66 before 0.162.0.
    'Mathlib.RingTheory.LinearDisjoint': (theorems: 67, definitions: 0),
    'Mathlib.RingTheory.MvPowerSeries.Restricted': (
      theorems: 48,
      definitions: 0,
    ),
    'Mathlib.RingTheory.MvPowerSeries.Trunc': (theorems: 46, definitions: 3),
    // 6 refused.
    'Mathlib.RingTheory.NonUnitalSubring.Basic': (
      theorems: 110,
      definitions: 2,
    ),
    'Mathlib.RingTheory.Perfection': (theorems: 84, definitions: 2),
    'Mathlib.RingTheory.Polynomial.Cyclotomic.Basic': (
      theorems: 56,
      definitions: 1,
    ),
    // 2 refused.
    'Mathlib.RingTheory.SimpleModule.Isotypic': (theorems: 48, definitions: 3),
    // 1 refused. 57 before 0.159.0.
    'Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet': (
      theorems: 64,
      definitions: 2,
    ),
    // 2 refused.
    'Mathlib.RingTheory.Valuation.Integers': (theorems: 51, definitions: 0),
  });
}
