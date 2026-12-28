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

  // `s ≤ t` between sets links to Lean's `⊆` (since 0.131.0), but not where
  // the theorem has its own order on them, which `≤` then is: about that
  // order, `s ≤ s` need not hold.
  group(
    'offline verification refuses, sets under a local order',
    skip: f.skip,
    () {
      // The theorem as certified: `s ⊆ s`, beside an order of another type.
      const honest = 'theorem own(s: Set(ℕ), o: LE(Set(ℤ))): s ⊆ s';
      const proof = 'proof own: by: exact fun x hx => hx';
      f.certifiedProject('module Off\n\n$honest\n$proof\n', 1);

      /// Restates the theorem of the certified project as [theorem], and makes
      /// the manifest accept the new source, as a forger would. When
      /// [localOrder], the certificate's `o` becomes an order on `Set ℕ`.
      Future<Map<String, Object?>> restated(
        String theorem, {
        required bool localOrder,
      }) async {
        if (localOrder) {
          final cert = File(
            '${f.tmp.path}/generated/certificate/certificate.plcert',
          );
          final lines = cert.readAsLinesSync();
          // `E <id> c <name> …`: the constant of the root namespace, once for
          // each level it is used at.
          Set<String> constants(String name) {
            final n = lines
                .firstWhere((l) => RegExp('^N \\d+ 0 s "$name"\$').hasMatch(l))
                .split(' ')[1];
            return {
              for (final l in lines)
                if (RegExp('^E \\d+ c $n( |\$)').hasMatch(l)) l.split(' ')[1],
            };
          }

          // `E <id> a <function> <argument>`: the one line of `Set ℤ`,
          // pointed at `ℕ` instead.
          final sets = constants('Set');
          final ints = constants('Int');
          final integers = lines.indexWhere((l) {
            final parts = l.split(' ');
            return l.startsWith('E ') &&
                parts[2] == 'a' &&
                sets.contains(parts[3]) &&
                ints.contains(parts[4]);
          });
          expect(integers, isNonNegative);
          final parts = lines[integers].split(' ');
          parts[4] = constants('Nat').single;
          lines[integers] = parts.join(' ');
          cert.writeAsStringSync('${lines.join('\n')}\n');
        }
        return f.restated('module Off\n\n$theorem\n$proof\n', 'own');
      }

      test('`≤` at a local order is not the certified `⊆`', () async {
        final r = await restated(
          'theorem own(s: Set(ℕ), o: LE(Set(ℕ))): s ≤ s',
          localOrder: true,
        );
        expect(r['status'], 'failed', reason: '$r');
        expect(r['reason'], contains('something else'));
      }, timeout: const Timeout(Duration(minutes: 10)));

      test('`≤` beside an order of another type is', () async {
        // Shows that [restated] forges what it must: only the local order
        // tells this one from the last.
        final r = await restated(
          'theorem own(s: Set(ℕ), o: LE(Set(ℤ))): s ≤ s',
          localOrder: false,
        );
        expect(r['status'], 'verified', reason: '$r');
        expect(r['link'], 'hash');
      }, timeout: const Timeout(Duration(minutes: 10)));
    },
  );

  group('offline verification refuses', skip: f.skip, () {
    f.certifiedProject(offlineInitOnly, 4);

    File certificate() =>
        File('${f.tmp.path}/generated/certificate/certificate.plcert');

    /// The index in the certificate's [lines] of the declaration (`D <kind>
    /// <name> <type> …`) of the project's [name].
    int declarationOf(String name, List<String> lines) {
      final id = lines
          .lastWhere((l) => l.startsWith('N ') && l.endsWith('"$name"'))
          .split(' ')[1];
      return lines.indexWhere(
        (l) => l.startsWith('D ') && l.split(' ')[2] == id,
      );
    }

    test(
      'a certificate whose project axiom states something else fails',
      () async {
        // Restate `Off.choice_free : ∀ n, n = n` as `searched`'s `∀ n, n + 0 =
        // n`: equal by the definition of `+` (the kernel accepts it, and
        // `uses_axiom`'s proof still checks), but not the ProofLang axiom's
        // statement.
        final lines = certificate().readAsLinesSync();
        final ax = declarationOf('choice_free', lines);
        expect(lines[ax], startsWith('D AX '));
        final searched = lines[declarationOf('searched', lines)].split(' ');
        lines[ax] = (lines[ax].split(' ')..[3] = searched[3]).join(' ');
        certificate().writeAsStringSync('${lines.join('\n')}\n');
        final r = await f.offlineRecords(f.tmp.path);
        expect(r['uses_axiom']!['status'], 'failed');
        expect(
          r['uses_axiom']!['reason'],
          contains('does not state the ProofLang axiom'),
        );
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test(
      'a project axiom that applies a λ states what its body does',
      () async {
        // `Off.choice_free : ∀ n, n = n` as `∀ n, (λ x, x = x) n`: one
        // statement since 0.148.0, whose hashes are β-reduced. Until then it
        // was refused.
        final lines = certificate().readAsLinesSync();
        final ax = declarationOf('choice_free', lines);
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
        certificate().writeAsStringSync('${lines.join('\n')}\n');
        final r = await f.offlineRecords(f.tmp.path);
        expect(
          r['uses_axiom']!['status'],
          'verified',
          reason: '${r['uses_axiom']}',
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
