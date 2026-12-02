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

/// The rose trees example against real Lean and Mathlib
/// (`example/lean_to_prooflang/roses/COMPARISON.md`): a nested type,
/// with mutual definitions and theorems over it and its sequences (since
/// 0.56.0), the tactic module and the automated one.
void main() {
  const dir = 'example/lean_to_prooflang/roses';
  String? workspace;
  String? skip;
  try {
    workspace = hostMathlibLocator().locate().workspace;
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  group('Roses example', skip: skip, () {
    test('both modules are kernel-verified by Lean', () async {
      final out = StringBuffer();
      final code = await runCli(['verify', dir], out: out, err: out);
      expect(code, 0, reason: '$out');
      expect('$out', contains('10 obligations: 10 verified, 0 failed, 0 open'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test(
      'the Lean baseline compiles and uses only standard axioms',
      () => expectBaselineCompilesWithStandardAxioms(workspace!, dir, [
        'RosesBaseline.size_pos',
        'RosesBaseline.size_bump',
        'RosesBaseline.sizes_bumps',
        'RosesBaseline.total_bump',
        'RosesBaseline.totals_bumps',
      ]),
      timeout: const Timeout(Duration(minutes: 5)),
    );
  });
}
