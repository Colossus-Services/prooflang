// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:test/test.dart';

import 'baseline_support.dart';

/// The trees-and-forests example against real Lean and Mathlib
/// (`example/lean_to_prooflang/forests/COMPARISON.md`): mutual types,
/// definitions and theorems (since 0.53.0), the tactic module and the
/// automated one.
void main() {
  const dir = 'example/lean_to_prooflang/forests';
  String? workspace;
  String? skip;
  try {
    workspace = hostMathlibLocator().locate().workspace;
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  group('Forests example', skip: skip, () {
    test('both modules are kernel-verified by Lean', () async {
      final out = StringBuffer();
      final code = await runCli(['verify', dir], out: out, err: out);
      expect(code, 0, reason: '$out');
      expect('$out', contains('16 obligations: 16 verified, 0 failed, 0 open'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test(
      'the Lean baseline compiles and uses only standard axioms',
      () => expectBaselineCompilesWithStandardAxioms(workspace!, dir, [
        'ForestsBaseline.size_pos',
        'ForestsBaseline.sizeF_nonneg',
        'ForestsBaseline.size_double',
        'ForestsBaseline.sizeF_doubleF',
        'ForestsBaseline.sum_double',
        'ForestsBaseline.sumF_doubleF',
        'ForestsBaseline.sum_le',
        'ForestsBaseline.sumF_le',
      ]),
      timeout: const Timeout(Duration(minutes: 5)),
    );
  });
}
