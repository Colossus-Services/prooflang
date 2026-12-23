// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
library;

import 'package:test/test.dart';

import 'offline_fixture.dart';

/// `∈` through `SetLike`, `∪` and `∩` of multisets and lists, `x ∈ ↑s` read
/// as `x ∈ s`, and a definition's `∀ ⦃x⦄` applied (since 0.135.0): the
/// generated Lean means what ProofLang reads, and offline verification links
/// each by hash. An extern's universes are named as Mathlib's own are: its
/// identity includes them.
void main() {
  final f = OfflineFixture();

  group('offline verification, collections that are no sets', skip: f.skip, () {
    f.certifiedProject('''
module Off

extern Subgroup(G: Type(u_3), a: Group(G)) → Type(u_3) = Subgroup from Mathlib.Algebra.Group.Subgroup.Defs
extern class SetLike(A: Type(u_1), B: outParam(Type(u_2))) → Sort(max(u_1 + 1, u_2 + 1)) = SetLike from Mathlib.Basic.SetLike.Basic
extern SetLikeCoe({A: Type(u_1)}, {B: outParam(Type(u_2))}, self: SetLike(A, B), a: A) → Set(B) = SetLike.coe from Mathlib.Basic.SetLike.Basic
extern Multiset(α: Type(u)) → Type(u) = Multiset from Mathlib.Data.Multiset.Defs
extern class Compl(α: Type(u_1)) → Type(u_1) = Compl from Mathlib.Order.Notation

definition Holds(p: Prop, _h: p) → Prop: p

definition Within(α: Type, s: Set(α), r: α → Prop) → Prop: ∀ ⦃x: α⦄: x ∈ s → r(x)

theorem subgroup(G: Type, i: Group(G), H: Subgroup(G), K: Subgroup(G), h: ∀ x ∈ H: x ∈ K, y: G, hy: y ∈ H): y ∈ K
proof subgroup: by: exact h y hy

theorem besideAnother(G: Type, i: Group(G), c: Compl(G), f: Fintype(G), H: Subgroup(G){i}, x: G, h: x ∈ H): x ∈ H
proof besideAnother: by: exact h

theorem generic(S: Type, G: Type, i: SetLike(S, G), K: S, x: G, h: x ∉ K): x ∉ K
proof generic: by: exact h

theorem coerced(S: Type, G: Type, i: SetLike(S, G), K: S, x: G, h: x ∈ (SetLikeCoe(K): Set(G))): Holds(x ∈ K, h)
proof coerced: by: exact h

theorem finite(α: Type, s: Finset(α), x: α, h: x ∈ s): Holds(x ∈ (SetLikeCoe(s): Set(α)), h)
proof finite: by: exact h

theorem multisets(α: Type, d: DecidableEq(α), s: Multiset(α), t: Multiset(α)): (s ∪ t) ∩ s = (s ∪ t) ∩ s
proof multisets: by: rfl

theorem lists(α: Type, d: DecidableEq(α), s: List(α), t: List(α)): (s ∪ t) ∩ s = (s ∪ t) ∩ s
proof lists: by: rfl

theorem byDefinition(α: Type, s: Set(α), r: α → Prop, h: Within(α, s, r), a: α, ha: a ∈ s): Holds(r(a), h(ha))
proof byDefinition: by: exact h ha
''', 8);

    test('are linked by hash', () async {
      final r = await f.offlineRecords(f.tmp.path);
      for (final name in [
        'subgroup',
        // Beside other classes at the group, which give no `∈`. As one of
        // them might be thought to give the `Group`, the subgroup's type
        // has to state its own.
        'besideAnother',
        'generic',
        'coerced',
        'finite',
        'multisets',
        'lists',
        'byDefinition',
      ]) {
        expect(r[name]!['link'], 'hash', reason: '${r[name]}');
        expect(r[name]!['status'], 'verified', reason: '${r[name]}');
      }
    }, timeout: const Timeout(Duration(minutes: 10)));
  });
}
