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
    // None refused.
    'Mathlib.RingTheory.Ideal.Maximal': (theorems: 28, definitions: 0),
    // 1 refused.
    'Mathlib.RingTheory.Ideal.Prime': (theorems: 27, definitions: 1),
    // 2 refused.
    'Mathlib.RingTheory.Ideal.Operations': (theorems: 203, definitions: 1),
    // 2 refused.
    'Mathlib.RingTheory.Ideal.Maps': (theorems: 190, definitions: 2),
    // 2 refused.
    'Mathlib.RingTheory.Ideal.Quotient.Defs': (theorems: 20, definitions: 1),
    // 7 refused.
    'Mathlib.RingTheory.Ideal.Quotient.Basic': (theorems: 15, definitions: 0),
    // 32 refused, most of them a quotient by an ideal of a quotient.
    'Mathlib.RingTheory.Ideal.Quotient.Operations': (
      theorems: 100,
      definitions: 0,
    ),
    // 1 refused.
    'Mathlib.RingTheory.PrincipalIdealDomain': (theorems: 67, definitions: 1),
    // 1 refused in each, about `Small.{w}`, whose universe `w` ProofLang
    // cannot state. It made the whole module fail in Lean before 0.138.0.
    'Mathlib.RingTheory.Finiteness.Basic': (theorems: 61, definitions: 0),
    'Mathlib.RingTheory.Noetherian.Basic': (theorems: 44, definitions: 0),
    // None refused.
    'Mathlib.RingTheory.Coprime.Basic': (theorems: 140, definitions: 1),
  });
}
