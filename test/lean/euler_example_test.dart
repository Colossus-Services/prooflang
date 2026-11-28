// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:test/test.dart';

import 'baseline_support.dart';

/// The Euler example end to end, against real Lean and Mathlib
/// (`example/lean_to_prooflang/euler/COMPARISON.md`).
void main() {
  const dir = 'example/lean_to_prooflang/euler';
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

  group('Euler example', skip: skip, () {
    test('import-lean reproduces Imported.prooflang exactly', () async {
      final (code, out) = await run([
        'import-lean',
        'Mathlib.FieldTheory.Finite.Basic',
        '--decl',
        'Nat.ModEq.pow_totient',
        '--module',
        'Imported',
      ]);
      expect(code, 0, reason: out);
      expect(out, File('$dir/Imported.prooflang').readAsStringSync());
    }, timeout: const Timeout(Duration(minutes: 5)));

    test(
      'the elementary proof, the bridge and the import are kernel-verified',
      () async {
        final (code, out) = await run(['verify', dir]);
        expect(code, 0, reason: out);
        // Euler (8), EulerAutomated (8), Bridge (1), Imported (1).
        expect(out, contains('18 obligations: 18 verified, 0 failed, 0 open'));
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test(
      'the Lean baseline compiles and uses only standard axioms',
      () => expectBaselineCompilesWithStandardAxioms(workspace!, dir, [
        'EulerBaseline.euler',
        'EulerBaseline.fermat',
      ]),
      timeout: const Timeout(Duration(minutes: 5)),
    );
  });
}
