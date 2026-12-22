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
