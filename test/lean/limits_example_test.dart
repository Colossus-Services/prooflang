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

/// The limits example against real Lean and Mathlib
/// (`example/lean_to_prooflang/limits/COMPARISON.md`): the Lean tactics of
/// its `by:` blocks must close every obligation in Lean too, not only
/// natively.
void main() {
  const dir = 'example/lean_to_prooflang/limits';
  String? workspace;
  String? skip;
  try {
    workspace = hostMathlibLocator().locate().workspace;
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  group('Limits example', skip: skip, () {
    test('both modules are kernel-verified by Lean', () async {
      // Limits (6) and, since 0.25.0, LimitsAutomated (14 since 0.26.0):
      // its `intro`, `obtain`, `use`, `suppose`, `cases` and `split` steps
      // and `strategy automatic` claims closed by Lean's own tactics too.
      final out = StringBuffer();
      final code = await runCli(['verify', dir], out: out, err: out);
      expect(code, 0, reason: '$out');
      expect('$out', contains('20 obligations: 20 verified, 0 failed, 0 open'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test(
      'the Lean baseline compiles and uses only standard axioms',
      () => expectBaselineCompilesWithStandardAxioms(workspace!, dir, [
        'LimitsBaseline.add_converges',
        'LimitsBaseline.limit_unique',
        'LimitsBaseline.inv_succ_converges',
      ]),
      timeout: const Timeout(Duration(minutes: 5)),
    );
  });
}
