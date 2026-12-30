// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on finite sets, added in
/// 0.133.0. Those on filters are in `import_roundtrip_filters_test.dart`:
/// test files run in parallel.
void main() {
  roundTripSuite(const {
    // 2 refused, which read back with another meaning. 155 before 0.137.0,
    // without `attach_cons`; 156 before 0.146.0.
    'Mathlib.Data.Finset.Image': (theorems: 158, definitions: 3),
    // 3 refused: at a decidability instance that search does not find.
    'Mathlib.Data.Finset.Filter': (theorems: 26, definitions: 0),
    // 78 before 0.135.0: `(s ∩ t).val` and `(s ∪ t).val`, of multisets.
    'Mathlib.Data.Finset.Lattice.Basic': (theorems: 80, definitions: 0),
    // None refused. 221 before 0.139.0, without `0` and `1` beside another
    // instance. `Finset.sup` and `inf` are definitions since 0.153.0.
    'Mathlib.Data.Finset.Lattice.Fold': (theorems: 225, definitions: 2),
    'Mathlib.Data.Finset.SDiff': (theorems: 60, definitions: 0),
    'Mathlib.Data.Finset.Disjoint': (theorems: 33, definitions: 0),
    // `Finset.range` itself is the prelude's.
    'Mathlib.Data.Finset.Range': (theorems: 25, definitions: 0),
    // 5 refused, about `disjiUnion`. 46 before 0.135.0: `map_disjiUnion`,
    // `x ∈ ↑s` for `x ∈ s`; 47 before 0.148.0, 48 before 0.153.0.
    'Mathlib.Data.Finset.Union': (theorems: 49, definitions: 1),
    // 1 refused: `powerset_card_disjiUnion`.
    'Mathlib.Data.Finset.Powerset': (theorems: 48, definitions: 2),
    'Mathlib.Data.Finset.Prod': (theorems: 71, definitions: 1),
    // 4 refused: `max` and `min` under `toDual` and `ofDual`.
    'Mathlib.Data.Finset.Max': (theorems: 104, definitions: 4),
    // None refused. 62 before 0.136.0: `\` beside a `Fintype`, which was
    // taken for a rival of the decidable equality.
    'Mathlib.Data.Finset.BooleanAlgebra': (theorems: 64, definitions: 0),
  });
}
