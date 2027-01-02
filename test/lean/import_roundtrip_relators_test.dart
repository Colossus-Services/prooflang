// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on relators, denumerable and
/// nonempty types, the continuation monad, the ordinals of a universe, groups of
/// matrices, sums in modules, compact systems, pseudometric spaces and separated
/// neighborhoods, added in 0.160.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Basic.Denumerable': (theorems: 22, definitions: 6),
    // None refused. 21 before 0.162.0.
    'Mathlib.Basic.Nonempty': (theorems: 22, definitions: 1),
    // None refused.
    'Mathlib.Control.Monad.Cont': (theorems: 30, definitions: 9),
    // 1 refused.
    'Mathlib.Logic.Relator': (theorems: 21, definitions: 7),
    // None refused.
    'Mathlib.SetTheory.Ordinal.Univ': (theorems: 22, definitions: 0),
    // None refused.
    'Mathlib.Topology.Algebra.Group.Matrix': (theorems: 24, definitions: 0),
    // None refused.
    'Mathlib.Topology.Algebra.InfiniteSum.Module': (
      theorems: 25,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.Topology.Compactness.CompactSystem': (
      theorems: 22,
      definitions: 1,
    ),
    // None refused.
    'Mathlib.Topology.MetricSpace.Pseudo.Lemmas': (
      theorems: 22,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.Topology.Separation.SeparatedNhds': (theorems: 23, definitions: 2),
  });
}
