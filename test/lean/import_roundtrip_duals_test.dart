// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on dual spaces,
/// determinants and linear maps as matrices, rings and power series, and
/// finite types and sets, added in 0.145.0.
void main() {
  roundTripSuite(const {
    // None refused, but for the modules that say otherwise.
    'Mathlib.Algebra.Ring.Defs': (theorems: 90, definitions: 11),
    'Mathlib.Algebra.Order.Star.Basic': (theorems: 64, definitions: 0),
    'Mathlib.Algebra.Order.Archimedean.Basic': (theorems: 47, definitions: 0),
    // 1 refused.
    'Mathlib.Algebra.BigOperators.Finsupp.Basic': (
      theorems: 126,
      definitions: 2,
    ),
    'Mathlib.LinearAlgebra.Basis.VectorSpace': (theorems: 34, definitions: 0),
    'Mathlib.LinearAlgebra.FiniteDimensional.Lemmas': (
      theorems: 33,
      definitions: 0,
    ),
    // `Subspace` is seen as the `Submodule` it abbreviates.
    'Mathlib.LinearAlgebra.Dual.Lemmas': (theorems: 108, definitions: 1),
    // 1 refused.
    'Mathlib.LinearAlgebra.Determinant': (theorems: 87, definitions: 1),
    'Mathlib.LinearAlgebra.Matrix.ToLin': (theorems: 152, definitions: 1),
    // 1 refused. 8 before 0.152.0, without a property of ring homomorphisms
    // applied to types it leaves implicit. 36 before 0.162.0.
    'Mathlib.RingTheory.LocalProperties.Basic': (theorems: 39, definitions: 12),
    // 7 refused. 65 before 0.157.0.
    'Mathlib.RingTheory.Localization.FractionRing': (
      theorems: 68,
      definitions: 2,
    ),
    // 4 refused.
    'Mathlib.RingTheory.PowerSeries.Basic': (theorems: 140, definitions: 16),
    'Mathlib.Data.Fintype.EquivFin': (theorems: 62, definitions: 10),
    'Mathlib.Data.Fintype.Order': (theorems: 34, definitions: 3),
    // 2 refused.
    'Mathlib.Data.Fintype.BigOperators': (theorems: 53, definitions: 0),
    'Mathlib.Data.Set.Finite.Lattice': (theorems: 63, definitions: 0),
    'Mathlib.Data.ENat.Lattice': (theorems: 74, definitions: 0),
    // 5 refused, on `List.range'` (`Nat.Icc_eq_range'`).
    'Mathlib.Order.Interval.Finset.Nat': (theorems: 38, definitions: 0),
  });
}
