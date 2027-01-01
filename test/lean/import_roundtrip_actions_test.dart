// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on algebras over a ring,
/// their homomorphisms and isomorphisms, and on group actions, added in
/// 0.137.0.
void main() {
  roundTripSuite(const {
    // None refused.
    'Mathlib.Algebra.Algebra.Defs': (theorems: 43, definitions: 1),
    // None refused.
    'Mathlib.Algebra.Algebra.Basic': (theorems: 60, definitions: 0),
    // 1 refused.
    'Mathlib.Algebra.Algebra.Hom': (theorems: 99, definitions: 4),
    // 4 refused. 173 before 0.157.0.
    'Mathlib.Algebra.Algebra.Equiv': (theorems: 174, definitions: 4),
    // None refused.
    'Mathlib.Algebra.Group.Action.Defs': (theorems: 151, definitions: 4),
    // None refused.
    'Mathlib.GroupTheory.GroupAction.Defs': (theorems: 107, definitions: 4),
  });
}
