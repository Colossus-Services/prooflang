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

/// The inequalities example against real Lean and Mathlib
/// (`example/lean_to_prooflang/inequalities/COMPARISON.md`): the Lean
/// tactics its `by:` blocks hold, and the automatic portfolio, must close
/// every obligation in Lean too, not only natively.
void main() {
  const dir = 'example/lean_to_prooflang/inequalities';
  String? workspace;
  String? skip;
  try {
    workspace = hostMathlibLocator().locate().workspace;
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  group('Inequalities example', skip: skip, () {
    test('both modules are kernel-verified by Lean', () async {
      final out = StringBuffer();
      final code = await runCli(['verify', dir], out: out, err: out);
      expect(code, 0, reason: '$out');
      expect('$out', contains('31 obligations: 31 verified, 0 failed, 0 open'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test(
      'the Lean baseline compiles and uses only standard axioms',
      () => expectBaselineCompilesWithStandardAxioms(workspace!, dir, [
        'InequalitiesBaseline.two_mul_le_add_sq',
        'InequalitiesBaseline.sum_of_squares',
        'InequalitiesBaseline.monotone_sum',
      ]),
      timeout: const Timeout(Duration(minutes: 5)),
    );
  });
}
