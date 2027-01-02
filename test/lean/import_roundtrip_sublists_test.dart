// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:test/test.dart';

import 'roundtrip_suite.dart';

/// The round trip ([roundTripSuite]) of the modules on sublists, association
/// lists, weak sequences, folds of finite sets, digits, quotients, partial
/// equivalences and restrictions of functions, added in 0.153.0.
void main() {
  roundTripSuite(const {
    'Mathlib.Basic.ENNReal.BigOperators': (theorems: 28, definitions: 0),
    'Mathlib.Basic.ENNReal.Real': (theorems: 82, definitions: 1),
    'Mathlib.Basic.IsEmpty.Basic': (theorems: 30, definitions: 0),
    'Mathlib.Basic.PEquiv': (theorems: 59, definitions: 0),
    'Mathlib.Data.Finset.Fold': (theorems: 28, definitions: 1),
    // 1 refused.
    'Mathlib.Data.List.AList': (theorems: 65, definitions: 5),
    'Mathlib.Data.List.Dedup': (theorems: 30, definitions: 0),
    'Mathlib.Data.List.Infix': (theorems: 51, definitions: 0),
    'Mathlib.Data.List.Sublists': (theorems: 55, definitions: 3),
    'Mathlib.Data.List.TakeDrop': (theorems: 29, definitions: 0),
    'Mathlib.Data.Matrix.Diagonal': (theorems: 75, definitions: 3),
    'Mathlib.Data.Nat.Digits.Lemmas': (theorems: 59, definitions: 2),
    'Mathlib.Data.Nat.PrimeFin': (theorems: 29, definitions: 1),
    // None refused. 74 before 0.159.0.
    'Mathlib.Data.Quot': (theorems: 76, definitions: 20),
    'Mathlib.Data.Set.Restrict': (theorems: 79, definitions: 4),
    'Mathlib.Data.WSeq.Basic': (theorems: 85, definitions: 18),
    'Mathlib.Data.WSeq.Relation': (theorems: 54, definitions: 3),
    // None refused. 95 before 0.159.0.
    'Mathlib.Logic.Equiv.Prod': (theorems: 97, definitions: 11),
  });
}
