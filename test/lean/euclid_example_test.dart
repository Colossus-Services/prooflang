// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'dart:convert';
import 'dart:io';

import 'package:path/path.dart' as p;
import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/lean/lean_messages.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:prooflang/src/lean/toolchain.dart';
import 'package:test/test.dart';

/// The Euclid example end to end, against real Lean and Mathlib
/// (`example/lean_to_prooflang/euclid/COMPARISON.md`).
void main() {
  const dir = 'example/lean_to_prooflang/euclid';
  String? workspace;
  String? skip;
  try {
    workspace = hostMathlibLocator().locate().workspace;
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  Future<(int, String)> run(List<String> args) async {
    final out = StringBuffer();
    final err = StringBuffer();
    final code = await runCli(args, out: out, err: err);
    return (code, '$out$err');
  }

  group('Euclid example', skip: skip, () {
    test('import-lean reproduces Imported.prooflang exactly', () async {
      final (code, out) = await run([
        'import-lean',
        'Mathlib.Data.Nat.Prime.Infinite',
        '--decl',
        'Nat.exists_infinite_primes',
        '--module',
        'Imported',
      ]);
      expect(code, 0, reason: out);
      expect(out, File('$dir/Imported.prooflang').readAsStringSync());
    }, timeout: const Timeout(Duration(minutes: 5)));

    test(
      'the imported and the optimized versions are kernel-verified',
      () async {
        final (code, out) = await run(['verify', dir]);
        expect(code, 0, reason: out);
        expect(out, contains('7 obligations: 7 verified, 0 failed, 0 open'));
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test('the Lean baseline compiles and uses only standard axioms', () async {
      final tmp = Directory.systemTemp.createTempSync('prooflang_baseline_');
      addTearDown(() => tmp.deleteSync(recursive: true));
      // Every Lean process runs in a directory with a `lean-toolchain`
      // file: elan picks the toolchain from it, so this works without an
      // elan default (as on CI). `lake` runs in the Mathlib workspace; the
      // baseline is compiled in its own folder, because `lean -o` needs the
      // input inside the working directory (it names the module from it).
      final env = await Process.run('lake', [
        'env',
        'printenv',
        'LEAN_PATH',
      ], workingDirectory: workspace);
      expect(env.exitCode, 0, reason: '${env.stdout}${env.stderr}');
      final leanPath = '${(env.stdout as String).trim()}:${tmp.path}';
      File(p.join(tmp.path, 'lean-toolchain'))
          .writeAsStringSync('${LeanToolchain.lean}\n');
      File('$dir/Baseline.lean').copySync(p.join(tmp.path, 'Baseline.lean'));
      final compile = await Process.run(
        'lean',
        ['-o', 'Baseline.olean', 'Baseline.lean'],
        environment: {'LEAN_PATH': leanPath},
        workingDirectory: tmp.path,
      );
      expect(compile.exitCode, 0, reason: '${compile.stdout}${compile.stderr}');
      File(p.join(tmp.path, 'Check.lean')).writeAsStringSync(
        'import Baseline\n'
        '#print axioms Baseline.euclid\n'
        '#print axioms Baseline.exists_prime_factor\n',
      );
      final audit = await Process.run(
        'lean',
        ['--json', 'Check.lean'],
        environment: {'LEAN_PATH': leanPath},
        workingDirectory: tmp.path,
      );
      expect(audit.exitCode, 0, reason: '${audit.stdout}${audit.stderr}');
      final reports = [
        for (final line in const LineSplitter().convert(audit.stdout as String))
          if (LeanMessage.tryParse(line) case final m?)
            ?parseAxiomReport(m.text),
      ];
      expect(reports, hasLength(2));
      for (final (_, axioms) in reports) {
        expect(
          axioms.toSet().difference({
            'propext',
            'Classical.choice',
            'Quot.sound',
          }),
          isEmpty,
        );
      }
    }, timeout: const Timeout(Duration(minutes: 5)));
  });
}
