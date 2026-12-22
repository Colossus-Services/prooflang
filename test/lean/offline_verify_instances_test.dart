// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
library;

import 'package:test/test.dart';

import 'offline_fixture.dart';

/// Offline verification of a theorem that states an instance (`f{i}`,
/// since 0.75.0): Lean's statement carries every instance as a term, so
/// converted back it cannot tell `le{x}(a, b)` from `a ≤ b` at the only
/// `x` in scope. It is linked by source, not refused as a different
/// statement. On a certificate of `Init` alone.
void main() {
  final f = OfflineFixture();

  group('offline verification, stated instances', skip: f.skip, () {
    f.certifiedProject('''
module Off

extern natLE → LE(ℕ) = instLENat from Init.Prelude

theorem stated(n ∈ ℕ): le{natLE}(n, n)
proof stated: by: exact Nat.le_refl n

theorem searched(n ∈ ℕ): n ≤ n
proof searched: by: exact Nat.le_refl n
''', 2);

    test('is linked by source: verified with trust, not a mismatch', () async {
      final r = await f.offlineRecords(f.tmp.path);
      // Strictly, a link by source is not full: not verified, and said
      // why — but not "states something else", which no trust lifts.
      expect(r['stated']!['link'], 'source', reason: '${r['stated']}');
      expect(r['stated']!['reason'], contains('states an instance'));
      expect(r['stated']!['reason'], isNot(contains('something else')));
      final trusted = await f.offlineRecords(f.tmp.path, trust: true);
      expect(trusted['stated']!['status'], 'verified');
      // Without braces, as before: linked by hash, strictly.
      expect(r['searched']!['status'], 'verified', reason: '${r['searched']}');
      expect(r['searched']!['link'], 'hash');
    }, timeout: const Timeout(Duration(minutes: 10)));
  });

  // A definition whose `≤` states its own order, as imports write one since
  // 0.129.0 (`IsTop`, `Monotone`): Lean's body, converted back, gives a
  // plain `b ≤ a` first, another hash, and the theorems using it were not
  // linked. `PreorderToLE` as an import declares it, Mathlib's universe name
  // (`u_2`) included: an extern's hash has its levels by name.
  group(
    'offline verification, a definition at its own order',
    skip: f.skip,
    () {
      f.certifiedProject('''
module Off

extern PreorderToLE({α: Type(u_2)}, self: Preorder(α)) → LE(α) = Preorder.toLE from Mathlib.Order.Defs.PartialOrder

definition Top({α: Type(u)}, x: LE(α), a: α) → Prop: ∀ b: α: le{x}(b, a)

definition Mono({α: Type(u)}, x: Preorder(α), f: α → α) → Prop: ∀ ⦃a: α⦄: ∀ ⦃b: α⦄: le{PreorderToLE{x}}(a, b) → le{PreorderToLE{x}}(f(a), f(b))

definition Plain({α: Type(u)}, x: LE(α), a: α) → Prop: ∀ b: α: b ≤ a

theorem top(α: Type, x: LE(α), a: α, h: Top(a)): Top(a)
proof top: by: exact h

theorem mono(α: Type, x: Preorder(α), f: α → α, h: Mono(f)): Mono(f)
proof mono: by: exact h

theorem plain(α: Type, x: LE(α), a: α, h: Plain(a)): Plain(a)
proof plain: by: exact h
''', 3);

      test('is linked, stated or plain', () async {
        final r = await f.offlineRecords(f.tmp.path);
        for (final name in ['top', 'mono', 'plain']) {
          expect(r[name]!['status'], 'verified', reason: '${r[name]}');
          expect(r[name]!['link'], 'hash', reason: '${r[name]}');
        }
      }, timeout: const Timeout(Duration(minutes: 10)));
    },
  );

  // The prelude's filters (since 0.130.0): `nhds` at one of two topologies,
  // which Lean's statement cannot tell from search's, and `finsetFilter`
  // short of its arguments, whose Lean term has a decidability instance
  // between them.
  group('offline verification, filters', skip: f.skip, () {
    f.certifiedProject('''
module Off

theorem searched(α: Type(u), s: TopologicalSpace(α), t: TopologicalSpace(α), a: α): nhds(a) = nhds(a)
proof searched: by: rfl

theorem stated(α: Type(u), s: TopologicalSpace(α), t: TopologicalSpace(α), a: α): nhds{s}(a) = nhds{s}(a)
proof stated: by: rfl

theorem members(α: Type(u), f: Filter(α), s: Set(α), h: s ∈ f): s ∈ f
proof members: by: exact h

theorem bare(α: Type(u), g: (α → Prop) → Finset(α) → Finset(α), h: g = finsetFilter): g = finsetFilter
proof bare: by: exact h

theorem partly(α: Type(u), p: α → Prop, g: Finset(α) → Finset(α), h: g = finsetFilter(p)): g = finsetFilter(p)
proof partly: by: exact h
''', 5);

    test('are linked, a stated instance by source', () async {
      final r = await f.offlineRecords(f.tmp.path);
      for (final name in ['searched', 'members', 'bare', 'partly']) {
        expect(r[name]!['link'], 'hash', reason: '${r[name]}');
        expect(r[name]!['status'], 'verified', reason: '${r[name]}');
      }
      expect(r['stated']!['link'], 'source', reason: '${r['stated']}');
      expect(r['stated']!['reason'], isNot(contains('something else')));
    }, timeout: const Timeout(Duration(minutes: 10)));
  });

  // `\` at a local `SDiff` beside an instance of a class outside the
  // prelude (since 0.126.0): an import states the instance there, but Lean's
  // statement of a theorem written `a \ b` must not read back as another.
  group('offline verification, `\\` beside another instance', skip: f.skip, () {
    f.certifiedProject(r'''
module Off

extern class SDiff(α: Type(u)) → Type(u) = SDiff from Init.Core
extern class Inhabited(α: Sort(u)) → Sort(max(1, u)) = Inhabited from Init.Prelude

theorem beside(α: Type, x: Inhabited(α), i: SDiff(α), a: α, b: α): a \ b = a \ b
proof beside: by: rfl

theorem alone(α: Type, i: SDiff(α), a: α, b: α): a \ b = a \ b
proof alone: by: rfl
''', 2);

    test('is linked by source, not refused as another statement', () async {
      final r = await f.offlineRecords(f.tmp.path);
      expect(r['beside']!['link'], 'source', reason: '${r['beside']}');
      expect(r['beside']!['reason'], isNot(contains('something else')));
      expect(r['alone']!['link'], 'hash', reason: '${r['alone']}');
    }, timeout: const Timeout(Duration(minutes: 10)));
  });
}
