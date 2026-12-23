// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
library;

import 'package:test/test.dart';

import 'offline_fixture.dart';

/// Declarations named by a word Lean or Mathlib reserves (since 0.134.0):
/// written quoted (`theorem «infix»`), which only Lean's source needs. Lean
/// reports and certifies them unquoted, so its audit "did not report on"
/// them, and offline "the certificate has no theorem" of the name.
void main() {
  final f = OfflineFixture();

  group('reserved words as names', skip: f.skip, () {
    // Certifying needs each verified by Lean first.
    f.certifiedProject('''
module Off

theorem at(n: ℕ): n + 0 = n
proof at: by: rfl

theorem infix(a: ℕ, b: ℕ): a + b = b + a
proof infix: by: exact Nat.add_comm a b

theorem citing(a: ℕ, b: ℕ): a + b + 0 = b + a
proof citing: by: rw [«at», «infix»]

definition meta(n: ℕ) → ℕ: n + 1

theorem about_meta(n: ℕ): meta(n) = n + 1
proof about_meta: by: rfl

structure to:
    include: ℕ

theorem about_to(t: to): t.include = t.include
proof about_to: by: rfl
''', 5);

    test('verify offline, linked by hash', () async {
      final r = await f.offlineRecords(f.tmp.path);
      for (final name in ['citing', 'about_meta', 'about_to']) {
        expect(r[name]!['status'], 'verified', reason: '${r[name]}');
        expect(r[name]!['link'], 'hash', reason: name);
      }
      // Reported by their Lean names.
      expect(
        r.values.where((x) => x['status'] != 'verified'),
        isEmpty,
        reason: '$r',
      );
      expect(r, hasLength(5));
    }, timeout: const Timeout(Duration(minutes: 10)));
  });
}
