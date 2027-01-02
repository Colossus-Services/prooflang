// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/cli/module_import.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:test/test.dart';

/// `import-lean` of many modules in one run (since 0.161.0): each is what it is
/// imported alone, and one that fails is told and stops no other.
void main() {
  String? skip;
  try {
    hostMathlibLocator().locate();
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib available: ${e.message.split('\n').first}';
  }

  test(
    'modules imported together are what each is alone',
    () async {
      final tmp = Directory.systemTemp.createTempSync('import_many_test_');
      addTearDown(() => tmp.deleteSync(recursive: true));
      Future<(int, String, String)> run(List<String> args) async {
        final out = StringBuffer();
        final err = StringBuffer();
        final code = await runCli(['import-lean', ...args], out: out, err: err);
        return (code, '$out', '$err');
      }

      const modules = ['Mathlib.Logic.Relator', 'Mathlib.Order.Iterate'];
      final (code, out, err) = await run([
        ...modules,
        'Mathlib.NoSuchModule',
        '--all',
        '--output-dir',
        tmp.path,
        '-j',
        '2',
      ]);
      expect(code, isNot(0));
      expect(out, contains('Imported 2 of 3 module(s)'));
      expect(
        err,
        contains('Mathlib.NoSuchModule: prooflang: the Lean exporter'),
      );
      for (final m in modules) {
        expect(out, contains('$m: Imported '));
        final alone = '${tmp.path}/alone.prooflang';
        final (aloneCode, _, aloneErr) = await run([
          m,
          '--all',
          '--module',
          'Imported.$m',
          '-o',
          alone,
        ]);
        expect(aloneCode, 0, reason: aloneErr);
        expect(
          File(fileOfModule(tmp.path, 'Imported.$m')).readAsStringSync(),
          File(alone).readAsStringSync(),
        );
      }
    },
    skip: skip,
    timeout: const Timeout(Duration(minutes: 5)),
  );
}
