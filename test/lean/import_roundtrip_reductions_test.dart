// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on affine spaces over a
/// scheme, the reduction of elliptic curves, projective spectra, Kummer
/// extensions, perfect closures, L-series that do not vanish, congruence
/// subgroups, slash actions, ramification, `p`-adic norms, Pythagorean triples,
/// the golden ratio, transcendence, bialgebras and power series, added in
/// 0.156.0.
void main() {
  roundTripSuite(const {
    // 2 refused. 28 before 0.157.0, which raises Lean's time limit for one, 29
    // before 0.159.0.
    'Mathlib.AlgebraicGeometry.AffineSpace': (theorems: 52, definitions: 2),
    // None refused. 47 before 0.162.0.
    'Mathlib.AlgebraicGeometry.EllipticCurve.Reduction': (
      theorems: 48,
      definitions: 3,
    ),
    // 5 refused. 38 before 0.158.0.
    'Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic': (
      theorems: 39,
      definitions: 0,
    ),
    // 17 refused. 9 before 0.157.0, 17 before 0.158.0.
    'Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal': (
      theorems: 19,
      definitions: 3,
    ),
    // None refused. 37 before 0.159.0.
    'Mathlib.FieldTheory.KummerExtension': (theorems: 38, definitions: 0),
    'Mathlib.FieldTheory.PurelyInseparable.PerfectClosure': (
      theorems: 37,
      definitions: 0,
    ),
    'Mathlib.NumberTheory.LSeries.Nonvanishing': (theorems: 21, definitions: 1),
    'Mathlib.NumberTheory.LSeries.ZMod': (theorems: 27, definitions: 0),
    'Mathlib.NumberTheory.ModularForms.CongruenceSubgroups': (
      theorems: 29,
      definitions: 4,
    ),
    // 1 refused.
    'Mathlib.NumberTheory.ModularForms.SlashActions': (
      theorems: 31,
      definitions: 1,
    ),
    // None refused. 36 before 0.157.0.
    'Mathlib.NumberTheory.NumberField.CanonicalEmbedding.PolarCoord': (
      theorems: 39,
      definitions: 2,
    ),
    'Mathlib.NumberTheory.Padics.PadicNorm': (theorems: 33, definitions: 1),
    // 2 refused.
    'Mathlib.NumberTheory.PythagoreanTriples': (theorems: 25, definitions: 3),
    'Mathlib.NumberTheory.RamificationInertia.Ramification': (
      theorems: 54,
      definitions: 0,
    ),
    'Mathlib.NumberTheory.Real.GoldenRatio': (theorems: 31, definitions: 1),
    'Mathlib.RingTheory.AlgebraicIndependent.Transcendental': (
      theorems: 31,
      definitions: 0,
    ),
    'Mathlib.RingTheory.Bialgebra.MonoidAlgebra': (
      theorems: 71,
      definitions: 2,
    ),
    // 1 refused. 31 before 0.157.0.
    'Mathlib.RingTheory.MvPowerSeries.Evaluation': (
      theorems: 33,
      definitions: 1,
    ),
    // 1 refused.
    'Mathlib.RingTheory.PowerSeries.Derivative': (theorems: 34, definitions: 2),
  });
}
