// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/process/lean_launcher.dart';
import 'package:test/test.dart';

/// `--nice` (since 0.150.0): Lean at a lower CPU priority ([LeanLauncher]).
/// No Lean runs here: `sh` stands for it.
void main() {
  const nice = LeanLauncher(nice: true);
  final skipWithoutNice = nice.canLowerPriority
      ? null
      : 'there is no `nice` program here';

  test('without --nice, a command is started as it is', () {
    final (program, arguments) = const LeanLauncher().commandFor('sh', ['-c']);
    expect([program, ...arguments], ['sh', '-c']);
  });

  group('with nice', () {
    /// The niceness of a process [launcher] starts, and of one *it* starts:
    /// what `ps` says of each.
    Future<List<int>> niceness(LeanLauncher launcher) async {
      final r = await launcher.run('sh', [
        '-c',
        r'ps -o nice= -p $$; sh -c "ps -o nice= -p \$\$; true"; true',
      ]);
      return [
        for (final line in (r.stdout as String).trim().split('\n'))
          int.parse(line.trim()),
      ];
    }

    test('a command and what it starts have a lower priority', () async {
      final usual = await niceness(const LeanLauncher());
      final lowered = await niceness(nice);
      expect(lowered, hasLength(2));
      // Capped by the system, where the tests themselves run at a high one.
      expect(lowered[0], greaterThan(usual[0]));
      expect(lowered[1], lowered[0]);
    });

    test('the exit code, folder and variables are the command\'s', () async {
      final dir = Directory.systemTemp.createTempSync('prooflang_nice_');
      addTearDown(() => dir.deleteSync(recursive: true));
      final r = await nice.run(
        'sh',
        ['-c', r'pwd -P; echo "$LEAN_PATH"; exit 3'],
        workingDirectory: dir.path,
        environment: {'LEAN_PATH': 'a:b'},
      );
      expect(r.exitCode, 3);
      expect((r.stdout as String).trim().split('\n'), [
        dir.resolveSymbolicLinksSync(),
        'a:b',
      ]);
    });

    test('killing the process kills the command (a timeout)', () async {
      // `exec`: `nice` becomes the command, it does not wait for it.
      final process = await nice.start('sh', ['-c', r'echo $$; exec sleep 60']);
      final printed = await process.stdout.first;
      expect(int.parse(String.fromCharCodes(printed).trim()), process.pid);
      expect(process.kill(), isTrue);
      expect(await process.exitCode, isNot(0));
    });

    test('a missing program is still reported as missing', () {
      expect(
        nice.run('prooflang-no-such-program', const []),
        throwsA(isA<ProcessException>()),
      );
    });
  }, skip: skipWithoutNice);

  test('where there is no `nice`, a command is started as it is', () {
    const launcher = LeanLauncher(nice: true, environment: {'PATH': ''});
    expect(launcher.canLowerPriority, isFalse);
    final (program, arguments) = launcher.commandFor('sh', ['-c']);
    expect([program, ...arguments], ['sh', '-c']);
  });

  test('the command line takes --nice before and after the command', () async {
    for (final args in [
      ['--nice', 'check', 'example/benchmark/05_positive_product.prooflang'],
      ['check', 'example/benchmark/05_positive_product.prooflang', '--nice'],
    ]) {
      final err = StringBuffer();
      final code = await runCli(args, out: StringBuffer(), err: err);
      expect(code, 0, reason: '$args: $err');
    }
  });
}
