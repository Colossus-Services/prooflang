// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
library;

import 'dart:io';

import 'package:test/test.dart';

import 'offline_fixture.dart';

/// What offline verification refuses: a forged axiom, a stale source, a
/// tampered or missing certificate; and that it needs no local search
/// store. On a certificate of `Init` alone (see `offline_fixture.dart`).
void main() {
  final f = OfflineFixture();

  group('offline verification refuses', skip: f.skip, () {
    f.certifiedProject(offlineInitOnly, 4);

    test(
      'a certificate whose project axiom states something else fails',
      () async {
        // Restate `Off.choice_free : ∀ n, n = n` as `∀ n, (λ x, x = x) n`:
        // definitionally equal (the kernel accepts it, and `uses_axiom`'s
        // proof still checks), but not the ProofLang axiom's statement.
        final cert = File(
          '${f.tmp.path}/generated/certificate/certificate.plcert',
        );
        final lines = cert.readAsLinesSync();
        String? axName;
        for (final l in lines.where((l) => l.startsWith('N '))) {
          if (l.endsWith('"choice_free"')) axName = l.split(' ')[1];
        }
        final ax = lines.indexWhere(
          (l) => l.startsWith('D AX ') && l.split(' ')[2] == axName,
        );
        final axParts = lines[ax].split(' ');
        // `E <type> f d <name> <domain> <body>`
        final pi = lines
            .firstWhere((l) => l.startsWith('E ${axParts[3]} f '))
            .split(' ');
        final v0 = lines
            .firstWhere((l) => RegExp(r'^E \d+ v 0$').hasMatch(l))
            .split(' ')[1];
        final next =
            1 +
            lines
                .where((l) => l.startsWith('E '))
                .map((l) => int.parse(l.split(' ')[1]))
                .reduce((a, b) => a > b ? a : b);
        final (lam, app, newPi) = (next, next + 1, next + 2);
        axParts[3] = '$newPi';
        lines
          ..[ax] = axParts.join(' ')
          ..insertAll(ax, [
            'E $lam l d ${pi[4]} ${pi[5]} ${pi[6]}',
            'E $app a $lam $v0',
            'E $newPi f d ${pi[4]} ${pi[5]} $app',
          ]);
        cert.writeAsStringSync('${lines.join('\n')}\n');
        final r = await f.offlineRecords(f.tmp.path);
        expect(r['uses_axiom']!['status'], 'failed');
        expect(
          r['uses_axiom']!['reason'],
          contains('does not state the ProofLang axiom'),
        );
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test('the certificate carries its search scripts', () async {
      // A machine with no local search store (a fresh checkout) regenerates
      // the same Lean from the scripts shipped in the certificate.
      final store = File('${f.tmp.path}/generated/lean/.prooflang-search.json');
      expect(store.existsSync(), isTrue);
      expect(
        File('${f.tmp.path}/generated/certificate/search.json').existsSync(),
        isTrue,
      );
      store.deleteSync();
      final r = await f.offlineRecords(f.tmp.path);
      expect(r['searched']!['status'], 'verified', reason: '${r['searched']}');
      expect(r['searched']!['link'], 'hash');
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('a source edited after certifying is not verified by it', () async {
      File('${f.tmp.path}/Off.prooflang').writeAsStringSync(
        offlineInitOnly.replaceFirst(
          'theorem size_leaf: size((leaf : Tree(ℕ))) = 0',
          'theorem size_leaf: size((leaf : Tree(ℕ))) = 0 + 0',
        ),
      );
      final r = await f.offlineRecords(f.tmp.path);
      expect(r['size_leaf']!['status'], 'failed');
      expect(r['size_leaf']!['reason'], contains('another version'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('a tampered certificate verifies nothing', () async {
      final cert = File(
        '${f.tmp.path}/generated/certificate/certificate.plcert',
      );
      final lines = cert.readAsLinesSync();
      // Give the last theorem the proof of the first one.
      final thms = [
        for (var i = 0; i < lines.length; i++)
          if (lines[i].startsWith('D THM ')) i,
      ];
      final last = lines[thms.last].split(' ');
      last[4] = lines[thms.first].split(' ')[4];
      lines[thms.last] = last.join(' ');
      cert.writeAsStringSync('${lines.join('\n')}\n');
      final (code, out) = await f.run(['verify', f.tmp.path, '--offline']);
      expect(code, 1);
      expect(out, contains('rejected the certificate'));
      expect(out, contains('0 verified'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test(
      'without a certificate, offline verification says how to get one',
      () async {
        Directory('${f.tmp.path}/generated/certificate')
            .deleteSync(recursive: true);
        final (code, out) = await f.run(['verify', f.tmp.path, '--offline']);
        expect(code, 1);
        expect(out, contains('prooflang build --certify'));
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );
  });
}
