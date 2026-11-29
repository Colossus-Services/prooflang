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
        // A recursive definition and an inductive type do not convert back:
        // their meaning is Lean's elaboration, so strict mode refuses.
        for (final t in ['gauss', 'size_leaf']) {
          expect(r[t]!['status'], 'failed', reason: t);
          expect(r[t]!['reason'], contains('not fully linked'), reason: t);
        }
        // An open theorem was never certified: it is not verified offline.
        expect(r['open_one']!['status'], 'failed');
        expect(r['open_one']!['reason'], contains('not in the certificate'));

        // Trusting Lean's elaboration accepts them, and says so.
        final trusted = await f.offlineRecords(f.tmp.path, trust: true);
        for (final t in ['gauss', 'size_leaf']) {
          expect(trusted[t]!['status'], 'verified', reason: t);
          expect(trusted[t]!['link'], 'source', reason: t);
        }
        expect(trusted['squares']!['link'], 'hash');
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );
  });
}
