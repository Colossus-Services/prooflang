// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
library;

import 'package:test/test.dart';

import 'offline_fixture.dart';

/// Offline verification compares the universe levels a source states with
/// the certificate's (since 0.142.0).
void main() {
  final f = OfflineFixture();

  group('offline verification of stated universe levels', skip: f.skip, () {
    String source(String statement) =>
        '''
module Off

extern Lift.{r, s}(α: Type(s)) → Type(max(s, r)) = ULift

theorem own$statement
proof own: by: rfl
''';
    const honest = '(α: Type(u), a: Lift.{v, u}(α)): a = a';
    f.certifiedProject(source(honest), 1);

    test('the certified levels link by hash', () async {
      final r = (await f.offlineRecords(f.tmp.path))['own']!;
      expect(r['status'], 'verified', reason: '$r');
      expect(r['link'], 'hash');
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('another level is another statement', () async {
      final r = await f.restated(
        source('(α: Type(u), a: Lift.{u, u}(α)): a = a'),
        'own',
      );
      expect(r['status'], 'failed', reason: '$r');
      expect(r['reason'], contains('something else'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('a level the source leaves out is not compared', () async {
      final r = await f.restated(
        source('(α: Type(u), a: Lift(α)): a = a'),
        'own',
      );
      expect(r['status'], 'verified', reason: '$r');
      expect(r['link'], 'hash');
    }, timeout: const Timeout(Duration(minutes: 10)));
  });
}
