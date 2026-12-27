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
    'Mathlib.Algebra.Group.TypeTags.Basic': (theorems: 64, definitions: 10),
    // 6 refused, 4 of them private to Mathlib. 138 before 0.140.0, without
    // those on `MulAut` and `AddAut`, whose elements Lean sees as the
    // isomorphisms these unfold to: they name the type.
    'Mathlib.Algebra.Group.End': (theorems: 166, definitions: 2),
    // None refused.
    'Mathlib.Algebra.Group.Conj': (theorems: 62, definitions: 5),
    // 8 refused.
    'Mathlib.Algebra.Group.Subgroup.Map': (theorems: 172, definitions: 2),
    // 2 refused.
    'Mathlib.Algebra.Group.Subgroup.Ker': (theorems: 200, definitions: 0),
    // 1 refused. 100 before 0.140.0, without the forms of
    // `Submonoid.closure_induction`.
    'Mathlib.Algebra.Group.Submonoid.Membership': (
      theorems: 104,
      definitions: 2,
    ),
    // None refused.
    'Mathlib.Algebra.Ring.Prod': (theorems: 33, definitions: 2),
    // None refused in these two. 93 and 178 before 0.140.0.
    'Mathlib.Algebra.Star.Basic': (theorems: 94, definitions: 1),
    'Mathlib.Algebra.Order.Module.Defs': (theorems: 180, definitions: 0),
  });
}
