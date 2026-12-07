// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
library;

import 'package:test/test.dart';

import 'offline_fixture.dart';

/// Offline verification of statements with implicit `∀` binders (since
/// 0.77.0): Lean's statement, converted back, has the same binder kinds
/// (a strict-implicit one too, and an implicit hypothesis), and a
/// definition over one compiles natively to Lean's (its digest has them).
/// On a certificate of `Init` alone.
void main() {
  final f = OfflineFixture();

  group('offline verification, binder kinds', skip: f.skip, () {
    f.certifiedProject('''
module Off

definition Mono(f: ℕ → ℕ) → Prop: ∀ {a, b: ℕ}: a ≤ b → f(a) ≤ f(b)

theorem strict_refl: ∀ ⦃a: ℕ⦄: a = a
proof strict_refl: by: intro a; rfl

theorem implicit_hyp(p: Prop): ∀ {h: p}: p
proof implicit_hyp: by: intro h; exact h

theorem mono_id: Mono(λ n: ℕ ↦ n)
proof mono_id: by: intro a b h; exact h
''', 3);

    test('link by hash, the definition by its native digest', () async {
      final r = await f.offlineRecords(f.tmp.path);
      for (final t in ['strict_refl', 'implicit_hyp', 'mono_id']) {
        expect(r[t]!['status'], 'verified', reason: '$t: ${r[t]}');
        expect(r[t]!['link'], 'hash', reason: t);
      }
    }, timeout: const Timeout(Duration(minutes: 10)));
  });
}
