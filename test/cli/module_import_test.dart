// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:async';
import 'dart:math';

import 'package:path/path.dart' as p;
import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/module_import.dart';
import 'package:prooflang/src/process/lean_launcher.dart';
import 'package:test/test.dart';

/// Many modules imported in one run (since 0.161.0), without Lean: how many are
/// imported at once, what one that fails does to the others, and what the
/// command line takes. `test/lean/import_many_test.dart` imports real ones.
void main() {
  ModuleImportRequest request(String module) => ModuleImportRequest(
    leanModule: module,
    module: 'Imported.$module',
    declarations: const ['--all'],
    output: null,
    workspace: '',
    launcher: const LeanLauncher(),
  );

  test('as many at once as asked, and each once', () async {
    var running = 0;
    var most = 0;
    final ended = <String>[];
    await importLeanModules(
      [for (var i = 0; i < 7; i++) request('M$i')],
      jobs: 3,
      run: (r) async {
        most = max(most, ++running);
        await Future<void>.delayed(const Duration(milliseconds: 5));
        running--;
        return (ok: true, out: r.leanModule, err: '');
      },
      done: (r, result) {
        expect(result.out, r.leanModule);
        ended.add(r.leanModule);
      },
    );
    expect(most, 3);
    expect(ended..sort(), ['M0', 'M1', 'M2', 'M3', 'M4', 'M5', 'M6']);
  });

  test('each is told as it ends, not in the order given', () async {
    final slow = Completer<ModuleImportResult>();
    final ended = <String>[];
    await importLeanModules(
      [request('Slow'), request('Quick')],
      jobs: 2,
      run: (r) => r.leanModule == 'Slow'
          ? slow.future
          : Future.value((ok: true, out: '', err: '')),
      done: (r, _) {
        ended.add(r.leanModule);
        if (r.leanModule == 'Quick') {
          slow.complete((ok: true, out: '', err: ''));
        }
      },
    );
    expect(ended, ['Quick', 'Slow']);
  });

  test('one that fails, or throws, stops no other', () async {
    final results = <String, ModuleImportResult>{};
    await importLeanModules(
      [request('Fails'), request('Throws'), request('Works')],
      jobs: 1,
      run: (r) async => switch (r.leanModule) {
        'Fails' => (ok: false, out: '', err: 'no'),
        'Throws' => throw StateError('broken'),
        _ => (ok: true, out: 'yes', err: ''),
      },
      done: (r, result) => results[r.leanModule] = result,
    );
    expect(results['Fails']!.ok, isFalse);
    expect(results['Throws']!.ok, isFalse);
    expect(results['Throws']!.err, contains('broken'));
    expect(results['Works']!.ok, isTrue);
  });

  test('a module is a file in the folders of its name', () {
    expect(
      fileOfModule('out', 'Imported.Mathlib.Logic.Basic'),
      p.join('out', 'Imported', 'Mathlib', 'Logic', 'Basic.prooflang'),
    );
  });

  test('the command line says what does not go together', () async {
    Future<void> refused(List<String> args, String message) async {
      final err = StringBuffer();
      final code = await runCli(
        ['import-lean', ...args],
        out: StringBuffer(),
        err: err,
      );
      expect(code, 64, reason: args.join(' '));
      expect('$err', contains(message));
    }

    await refused(['A', 'B', '--all'], 'or --output-dir to import more');
    await refused(['--all', '--output-dir', 'd'], 'Give the Lean modules');
    await refused([
      'A',
      '--decl',
      'x',
      '--output-dir',
      'd',
    ], '--output-dir goes with --all');
    await refused([
      'A',
      '--all',
      '--output-dir',
      'd',
      '-o',
      'f.prooflang',
    ], 'without --output');
    for (final jobs in ['0', '-1', 'many']) {
      await refused([
        'A',
        '--all',
        '--output-dir',
        'd',
        '--jobs=$jobs',
      ], '--jobs must be a positive number');
    }
  });
}
