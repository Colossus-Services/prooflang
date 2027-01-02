// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on graded monoids and rings,
/// weights and trace forms of Lie algebras, subrings of the opposite ring, Kleene
/// algebras, star homomorphisms, categories of semigroups and modules, and
/// complexes in three variables, added in 0.155.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.BigOperators.Group.Multiset.Basic': (
      theorems: 62,
      definitions: 1,
    ),
    // 3 refused.
    'Mathlib.Algebra.Category.ModuleCat.Semi': (theorems: 49, definitions: 3),
    'Mathlib.Algebra.Category.Semigrp.Basic': (theorems: 110, definitions: 6),
    'Mathlib.Algebra.CharP.Two': (theorems: 38, definitions: 0),
    'Mathlib.Algebra.DirectSum.Internal': (theorems: 37, definitions: 0),
    // 6 refused.
    'Mathlib.Algebra.GradedMonoid': (theorems: 51, definitions: 7),
    'Mathlib.Algebra.Group.Submonoid.MulOpposite': (
      theorems: 96,
      definitions: 2,
    ),
    'Mathlib.Algebra.Group.Subsemigroup.MulOpposite': (
      theorems: 80,
      definitions: 2,
    ),
    'Mathlib.Algebra.Homology.BifunctorAssociator': (
      theorems: 49,
      definitions: 0,
    ),
    // None refused. 1 before 0.162.0.
    'Mathlib.Algebra.Homology.Factorizations.CM5a': (
      theorems: 4,
      definitions: 0,
    ),
    'Mathlib.Algebra.Lie.IdealOperations': (theorems: 35, definitions: 1),
    // 7 refused.
    'Mathlib.Algebra.Lie.TraceForm': (theorems: 30, definitions: 0),
    'Mathlib.Algebra.Lie.Weights.Chain': (theorems: 35, definitions: 2),
    // 1 refused.
    'Mathlib.Algebra.Lie.Weights.RootSystem': (theorems: 35, definitions: 0),
    'Mathlib.Algebra.MvPolynomial.Division': (theorems: 38, definitions: 1),
    'Mathlib.Algebra.Order.Floor.Div': (theorems: 41, definitions: 0),
    'Mathlib.Algebra.Order.Kleene': (theorems: 47, definitions: 1),
    'Mathlib.Algebra.Order.Ring.Archimedean': (theorems: 38, definitions: 0),
    'Mathlib.Algebra.Order.UpperLower': (theorems: 64, definitions: 0),
    'Mathlib.Algebra.Polynomial.Smeval': (theorems: 35, definitions: 2),
    'Mathlib.Algebra.Ring.Submonoid.Pointwise': (theorems: 34, definitions: 0),
    // 6 refused.
    'Mathlib.Algebra.Ring.Subring.MulOpposite': (theorems: 40, definitions: 1),
    // 4 refused.
    'Mathlib.Algebra.Ring.Subsemiring.MulOpposite': (
      theorems: 42,
      definitions: 1,
    ),
    'Mathlib.Algebra.Star.MonoidHom': (theorems: 49, definitions: 3),
    'Mathlib.Algebra.WithConv': (theorems: 46, definitions: 1),
  });
}
