// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on coinvariants and the
/// low-degree (co)homology of groups, `p`-groups and exponents, nilpotent Lie
/// algebras, free magmas, direct limits, injective modules, tropical numbers
/// and reduction modulo an interval, added in 0.153.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Algebra.Colimit.DirectLimit': (theorems: 94, definitions: 0),
    // 3 refused.
    'Mathlib.Algebra.Colimit.Module': (theorems: 34, definitions: 2),
    'Mathlib.Algebra.ContinuedFractions.Translations': (
      theorems: 31,
      definitions: 0,
    ),
    // 8 refused.
    'Mathlib.Algebra.Free': (theorems: 136, definitions: 14),
    'Mathlib.Algebra.Group.Invertible.Defs': (theorems: 33, definitions: 2),
    // None refused. 76 before 0.162.0.
    'Mathlib.Algebra.Group.Subsemigroup.Defs': (theorems: 78, definitions: 2),
    // 3 refused.
    'Mathlib.Algebra.Lie.Nilpotent': (theorems: 88, definitions: 7),
    // 3 refused.
    'Mathlib.Algebra.Lie.Submodule': (theorems: 142, definitions: 3),
    // 6 refused.
    'Mathlib.Algebra.Module.Injective': (theorems: 31, definitions: 2),
    // 1 refused.
    'Mathlib.Algebra.Module.Submodule.Invariant': (
      theorems: 28,
      definitions: 0,
    ),
    'Mathlib.Algebra.MonoidAlgebra.Degree': (theorems: 71, definitions: 1),
    'Mathlib.Algebra.MonoidAlgebra.MapDomain': (theorems: 141, definitions: 4),
    // None refused. 108 before 0.159.0.
    'Mathlib.Algebra.Order.CauSeq.Basic': (theorems: 125, definitions: 5),
    'Mathlib.Algebra.Order.Group.PosPart': (theorems: 118, definitions: 0),
    'Mathlib.Algebra.Order.Monovary': (theorems: 212, definitions: 0),
    'Mathlib.Algebra.Order.ToIntervalMod': (theorems: 263, definitions: 2),
    'Mathlib.Algebra.Polynomial.Degree.TrailingDegree': (
      theorems: 78,
      definitions: 2,
    ),
    'Mathlib.Algebra.Tropical.Basic': (theorems: 126, definitions: 3),
    'Mathlib.GroupTheory.Exponent': (theorems: 129, definitions: 2),
    'Mathlib.GroupTheory.PGroup': (theorems: 133, definitions: 2),
    // 1 refused.
    'Mathlib.GroupTheory.Perm.Cycle.Factors': (theorems: 76, definitions: 1),
    'Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup': (
      theorems: 67,
      definitions: 0,
    ),
    // 6 refused. 38 before 0.154.0, 40 before 0.157.0.
    'Mathlib.RepresentationTheory.Coinvariants': (theorems: 44, definitions: 0),
    // 12 refused. 90 before 0.154.0, 99 before 0.157.0, 131 before 0.159.0.
    // 13 definitions before 0.159.0: `H1π` and `H2π` are externs, as others
    // mention them.
    'Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree': (
      theorems: 147,
      definitions: 11,
    ),
    // 15 refused. 103 before 0.154.0, 105 before 0.157.0, 130 before 0.159.0.
    'Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree': (
      theorems: 150,
      definitions: 19,
    ),
  });
}
