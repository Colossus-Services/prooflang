// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
library;

import 'dart:convert';
import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:test/test.dart';

/// `build --certify` (with Lean) then `verify --offline` (ProofLang's own
/// kernel, no Lean): what offline verification accepts, and what it
/// refuses — a stale source, a tampered certificate, a missing one.
void main() {
  String? packages;
  String? skip;
  try {
    packages = hostMathlibLocator().locate().packagesDir;
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  const source = '''
module Off

axiom choice_free: ∀ n ∈ ℕ: n = n

definition sum_to(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        k + 1 ↦ sum_to(k) + (k + 1)

inductive Tree(α: Type):
    leaf
    node(left: Tree(α), value ∈ α, right: Tree(α))

definition size(t: Tree(α)) → ℕ:
    match t:
        leaf ↦ 0
        node(l, v, r) ↦ size(l) + 1 + size(r)

theorem gauss(n ∈ ℕ): 2 * sum_to(n) = n * (n + 1)
proof gauss: strategy induction(on = n)

theorem size_leaf: size((leaf : Tree(ℕ))) = 0
proof size_leaf: by: rfl

theorem uses_axiom(m ∈ ℕ): m = m
proof uses_axiom: by: exact choice_free m

theorem squares(a, b ∈ ℝ): (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2
proof squares: strategy automatic

theorem open_one(n ∈ ℕ): n ≤ n * n + 1
''';

  Future<(int, String)> run(List<String> args) async {
    final out = StringBuffer();
    final code = await runCli(
      [
        ...args,
        if (args.first != 'verify' || !args.contains('--offline')) ...[
          '--lean-packages',
          packages!,
        ],
      ],
      out: out,
      err: out,
    );
    return (code, '$out');
  }

  Future<Map<String, Map<String, Object?>>> offlineRecords(String dir) async {
    final out = StringBuffer();
    await runCli(
      ['verify', dir, '--offline', '--format', 'json'],
      out: out,
      err: StringBuffer(),
    );
    final text = out.toString();
    final json =
        jsonDecode(text.substring(text.lastIndexOf('{\n  "version"'))) as Map;
    return {
      for (final r in (json['records'] as List).cast<Map<String, Object?>>())
        (r['declaration'] as String).split('.').last: r,
    };
  }

  group('offline verification', skip: skip, () {
    late Directory tmp;
    setUp(() async {
      tmp = Directory.systemTemp.createTempSync('prooflang_offline_');
      File('${tmp.path}/Off.prooflang').writeAsStringSync(source);
      final (code, out) = await run(['build', tmp.path, '--certify']);
      expect(code, 0, reason: out);
      expect(out, contains('Certificate: 4 obligation(s)'));
    });
    tearDown(() => tmp.deleteSync(recursive: true));

    test(
      'certified proofs verify without Lean, statements linked by hash',
      () async {
        final r = await offlineRecords(tmp.path);
        for (final t in ['gauss', 'size_leaf', 'uses_axiom', 'squares']) {
          expect(r[t]!['status'], 'verified', reason: '$t: ${r[t]}');
          expect(r[t]!['checker'], 'prooflangKernel');
          expect(r[t]!['link'], 'hash', reason: t);
        }
        // A declared ProofLang axiom is allowed, and reported.
        expect(r['uses_axiom']!['axioms'], contains('Off.choice_free'));
        // An open theorem was never certified: it is not verified offline.
        expect(r['open_one']!['status'], 'failed');
        expect(r['open_one']!['reason'], contains('not in the certificate'));
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test('a source edited after certifying is not verified by it', () async {
      File('${tmp.path}/Off.prooflang').writeAsStringSync(
        source.replaceFirst(
          'theorem size_leaf: size((leaf : Tree(ℕ))) = 0',
          'theorem size_leaf: size((leaf : Tree(ℕ))) = 0 + 0',
        ),
      );
      final r = await offlineRecords(tmp.path);
      expect(r['size_leaf']!['status'], 'failed');
      expect(r['size_leaf']!['reason'], contains('another version'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('a tampered certificate verifies nothing', () async {
      final cert = File('${tmp.path}/generated/certificate/certificate.plcert');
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
      final (code, out) = await run(['verify', tmp.path, '--offline']);
      expect(code, 1);
      expect(out, contains('rejected the certificate'));
      expect(out, contains('0 verified'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test(
      'without a certificate, offline verification says how to get one',
      () async {
        Directory('${tmp.path}/generated/certificate')
            .deleteSync(recursive: true);
        final (code, out) = await run(['verify', tmp.path, '--offline']);
        expect(code, 1);
        expect(out, contains('prooflang build --certify'));
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );
  });
}
