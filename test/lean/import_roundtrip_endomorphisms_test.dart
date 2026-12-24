// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on endomorphisms and
/// conjugation in groups, images and kernels of subgroups, products of
/// rings, star operations and ordered modules, added in 0.139.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Algebra.Group.TypeTags.Basic': (theorems: 64, definitions: 8),
    // 34 refused, most of them on `MulAut` and `AddAut`, whose elements
    // Lean sees as the isomorphisms these unfold to.
    'Mathlib.Algebra.Group.End': (theorems: 138, definitions: 2),
    // None refused.
    'Mathlib.Algebra.Group.Conj': (theorems: 62, definitions: 5),
    // 8 refused.
    'Mathlib.Algebra.Group.Subgroup.Map': (theorems: 172, definitions: 2),
    // 2 refused.
    'Mathlib.Algebra.Group.Subgroup.Ker': (theorems: 200, definitions: 0),
    // 5 refused, 4 of them forms of `Submonoid.closure_induction`.
    'Mathlib.Algebra.Group.Submonoid.Membership': (
      theorems: 100,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.Algebra.Ring.Prod': (theorems: 33, definitions: 2),
    // 1 refused: `star_ofNat`, about a numeral that is a variable.
    'Mathlib.Algebra.Star.Basic': (theorems: 93, definitions: 0),
    // 2 refused.
    'Mathlib.Algebra.Order.Module.Defs': (theorems: 178, definitions: 0),
  });
}
