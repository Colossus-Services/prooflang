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

/// The derivatives example against real Lean and Mathlib
/// (`example/lean_to_prooflang/derivatives/COMPARISON.md`): the tactic
/// module and the automated one, whose structured steps and automatic
/// claims Lean must close too.
void main() {
  const dir = 'example/lean_to_prooflang/derivatives';
  String? workspace;
  String? skip;
  try {
    workspace = hostMathlibLocator().locate().workspace;
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  group('Derivatives example', skip: skip, () {
    test('both modules are kernel-verified by Lean', () async {
      final out = StringBuffer();
      final code = await runCli(['verify', dir], out: out, err: out);
      expect(code, 0, reason: '$out');
      expect('$out', contains('19 obligations: 19 verified, 0 failed, 0 open'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test(
      'the Lean baseline compiles and uses only standard axioms',
      () => expectBaselineCompilesWithStandardAxioms(workspace!, dir, [
        'DerivativeBaseline.square_deriv',
        'DerivativeBaseline.add_deriv',
        'DerivativeBaseline.scalar_deriv',
        'DerivativeBaseline.deriv_bounded',
        'DerivativeBaseline.deriv_continuous',
        'DerivativeBaseline.mul_deriv',
        'DerivativeBaseline.comp_affine_deriv',
      ]),
      timeout: const Timeout(Duration(minutes: 5)),
    );
  });
}
