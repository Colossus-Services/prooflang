// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
library;

import 'package:test/test.dart';

import 'offline_fixture.dart';

/// What offline verification accepts, strictly and with trust, for a
/// certificate that reaches into Mathlib (see `offline_fixture.dart`).
void main() {
  final f = OfflineFixture();

  group('offline verification, with the library', skip: f.skip, () {
    f.certifiedProject(offlineSource, 5);

    test(
      'fully linked proofs verify without Lean; the rest need trust',
      () async {
        final r = await f.offlineRecords(f.tmp.path);
        // Statement, library (pinned) and axiom all linked by hash.
        for (final t in ['uses_axiom', 'squares']) {
          expect(r[t]!['status'], 'verified', reason: '$t: ${r[t]}');
          expect(r[t]!['checker'], 'prooflangKernel');
          expect(r[t]!['link'], 'hash', reason: t);
        }
        // A declared ProofLang axiom is allowed (it states the ProofLang
        // axiom), and reported.
        expect(r['uses_axiom']!['axioms'], contains('Off.choice_free'));
        // A recursive definition (`sum_to`, Lean's `brecOn` compilation)
        // and one over an inductive type (`size` on `Tree`) do not convert
        // back, but are *proved* equal to ProofLang's native compilation,
        // and `Tree` is the native one by digest: linked, strictly.
        for (final t in ['gauss', 'size_leaf']) {
          expect(r[t]!['status'], 'verified', reason: '$t: ${r[t]}');
          expect(r[t]!['link'], 'hash', reason: t);
        }
        // An open theorem was never certified: it is not verified offline.
        expect(r['open_one']!['status'], 'failed');
        expect(r['open_one']!['reason'], contains('not in the certificate'));

        // Trusting Lean's elaboration changes nothing for linked proofs.
        final trusted = await f.offlineRecords(f.tmp.path, trust: true);
        for (final t in ['gauss', 'size_leaf', 'squares']) {
          expect(trusted[t]!['status'], 'verified', reason: t);
          expect(trusted[t]!['link'], 'hash', reason: t);
        }
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test('the kernel checks the library certificate quickly', () async {
      // ~7000 Mathlib declarations: 2.7 s locally since the lazy-δ failure
      // cache (25 s before it, all but 3 s in one `simp` proof). A generous
      // bound, so a regression shows and a slow runner does not fail it.
      final (code, out) = await f.run(['verify', f.tmp.path, '--offline']);
      expect(code, 1, reason: out); // strict: some theorems are not linked
      final m = RegExp(
        r'(\d+) declarations checked by the ProofLang kernel in (\d+) ms',
      ).firstMatch(out);
      expect(m, isNotNull, reason: out);
      expect(int.parse(m!.group(1)!), greaterThan(5000));
      expect(int.parse(m.group(2)!), lessThan(20000), reason: m.group(0));
    }, timeout: const Timeout(Duration(minutes: 10)));
  });
}
