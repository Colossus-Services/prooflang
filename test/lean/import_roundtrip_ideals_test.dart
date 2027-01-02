// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on ideals and their
/// quotients, on principal ideals, and on finite and Noetherian modules,
/// added in 0.138.0.
void main() {
  roundTripSuite(const {
    // None refused in these three.
    'Mathlib.RingTheory.Ideal.Defs': (theorems: 20, definitions: 0),
    'Mathlib.RingTheory.Ideal.Basic': (theorems: 24, definitions: 0),
    'Mathlib.RingTheory.Ideal.Lattice': (theorems: 13, definitions: 0),
    // None refused. 74 before 0.139.0, without `0` and `1` of a set, whose
    // instances are not registered.
    'Mathlib.RingTheory.Ideal.Span': (theorems: 76, definitions: 1),
    // None refused in these two.
    'Mathlib.RingTheory.Ideal.Maximal': (theorems: 28, definitions: 0),
    'Mathlib.RingTheory.Ideal.Prime': (theorems: 28, definitions: 1),
    // 1 refused.
    'Mathlib.RingTheory.Ideal.Operations': (theorems: 204, definitions: 2),
    // 1 refused.
    'Mathlib.RingTheory.Ideal.Maps': (theorems: 191, definitions: 2),
    // 1 refused.
    'Mathlib.RingTheory.Ideal.Quotient.Defs': (theorems: 21, definitions: 2),
    // 1 refused. 15 before 0.146.0.
    'Mathlib.RingTheory.Ideal.Quotient.Basic': (theorems: 19, definitions: 0),
    // 23 refused, most of them a quotient by an ideal of a quotient. 107 before
    // 0.157.0, 108 before 0.158.0.
    'Mathlib.RingTheory.Ideal.Quotient.Operations': (
      theorems: 109,
      definitions: 0,
    ),
    // None refused.
    'Mathlib.RingTheory.PrincipalIdealDomain': (theorems: 68, definitions: 1),
    // None refused. 61 before 0.142.0, which states the universe `w` of
    // `Small.{w}` (`Module.Finite.shrink`).
    'Mathlib.RingTheory.Finiteness.Basic': (theorems: 62, definitions: 0),
    // None refused. 44 before 0.162.0, without the one at an instance an `∃`
    // binds (`Module.exists_finite_presentation`).
    'Mathlib.RingTheory.Noetherian.Basic': (theorems: 45, definitions: 0),
    // None refused.
    'Mathlib.RingTheory.Coprime.Basic': (theorems: 140, definitions: 1),
  });
}
