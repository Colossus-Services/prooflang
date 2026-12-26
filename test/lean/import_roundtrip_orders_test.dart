// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the order and set modules added
/// since 0.128.0, the 54th on.
void main() {
  roundTripSuite(const {
    // Since 0.128.0, the 54th to 63rd modules. No theorem refused, but
    // `Order.RelIso.Basic`'s 4: coercions of a written-out relation
    // morphism (`RelIso.coe_fn_mk`, three `swapEquiv_symm_apply`) that do
    // not read back. Before 0.139.0 also `RelHom.mk.sizeOf_spec` and its two
    // siblings (a numeral at an instance built from the arguments), before
    // 0.140.0 `RelIso.ofBijective_coe`.
    'Mathlib.Order.Monotone.Defs': (theorems: 100, definitions: 9),
    'Mathlib.Data.Set.Lattice.Bounded': (theorems: 157, definitions: 0),
    'Mathlib.Order.Cover': (theorems: 179, definitions: 0),
    'Mathlib.Order.BooleanAlgebra.Set': (theorems: 237, definitions: 1),
    'Mathlib.Order.Interval.Set.UnorderedInterval': (
      theorems: 88,
      definitions: 3,
    ),
    'Mathlib.Data.Set.Pairwise.Basic': (theorems: 90, definitions: 1),
    'Mathlib.Order.RelIso.Basic': (theorems: 199, definitions: 2),
    'Mathlib.Order.Minimal': (theorems: 175, definitions: 0),
    'Mathlib.Order.ConditionallyCompleteLattice.Basic': (
      theorems: 123,
      definitions: 1,
    ),
    // `IsWeakAntichain.eq`'s hypothesis `StrongLT a b` is ascribed in the
    // generated Lean, which read it as a binder before 0.128.0.
    'Mathlib.Order.Antichain': (theorems: 94, definitions: 4),
    // Since 0.129.0. No definitions: the module's instances are keyed on
    // them (`Order.succ` by an instance hypothesis, `[∀ a, Decidable (succ a
    // = a)]`, without which 8 theorems failed in Lean).
    'Mathlib.Order.SuccPred.Basic': (theorems: 239, definitions: 0),
    // `lattice`'s body states `IsSimpleOrder.linearOrder`, which is not
    // registered as an instance: left to search, the module failed in Lean.
    // 177 before 0.135.0: `SetLike.covBy_iff`, its primed form, `isAtom_iff`
    // and `isCoatom_iff`, whose order was taken for a rival of their `∈`.
    'Mathlib.Order.Atoms': (theorems: 181, definitions: 3),
  });
}
