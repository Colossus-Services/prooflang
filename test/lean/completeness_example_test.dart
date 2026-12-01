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

/// The completeness example against real Lean and Mathlib
/// (`example/lean_to_prooflang/completeness/COMPARISON.md`): the tactic
/// module and the automated one, over Mathlib's `sSup` by an extern.
void main() {
  const dir = 'example/lean_to_prooflang/completeness';
  String? workspace;
  String? skip;
  try {
    workspace = hostMathlibLocator().locate().workspace;
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  group('Completeness example', skip: skip, () {
    test('both modules are kernel-verified by Lean', () async {
      final out = StringBuffer();
      final code = await runCli(['verify', dir], out: out, err: out);
      expect(code, 0, reason: '$out');
      expect('$out', contains('16 obligations: 16 verified, 0 failed, 0 open'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test(
      'the Lean baseline compiles and uses only standard axioms',
      () => expectBaselineCompilesWithStandardAxioms(workspace!, dir, [
        'CompletenessBaseline.sup_bounds',
        'CompletenessBaseline.sup_least',
        'CompletenessBaseline.sup_approx',
        'CompletenessBaseline.sup_between',
        'CompletenessBaseline.value_mem',
        'CompletenessBaseline.values_nonempty',
        'CompletenessBaseline.values_bounded',
        'CompletenessBaseline.monotone_converges',
        'CompletenessBaseline.inf_bounds',
        'CompletenessBaseline.inf_greatest',
        'CompletenessBaseline.value_le_supseq',
        'CompletenessBaseline.supseq_values',
        'CompletenessBaseline.sqrt_two_sup',
      ]),
      timeout: const Timeout(Duration(minutes: 5)),
    );
  });
}
