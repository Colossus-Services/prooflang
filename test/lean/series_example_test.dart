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

/// The series example against real Lean and Mathlib
/// (`example/lean_to_prooflang/series/COMPARISON.md`): the tactic module
/// and the automated one (since 0.46.0).
void main() {
  const dir = 'example/lean_to_prooflang/series';
  String? workspace;
  String? skip;
  try {
    workspace = hostMathlibLocator().locate().workspace;
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  group('Series example', skip: skip, () {
    test('both modules are kernel-verified by Lean', () async {
      final out = StringBuffer();
      final code = await runCli(['verify', dir], out: out, err: out);
      expect(code, 0, reason: '$out');
      expect('$out', contains('11 obligations: 11 verified, 0 failed, 0 open'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test(
      'the Lean baseline compiles and uses only standard axioms',
      () => expectBaselineCompilesWithStandardAxioms(workspace!, dir, [
        'SeriesBaseline.telescope',
        'SeriesBaseline.geom_sum',
        'SeriesBaseline.partial_fractions',
        'SeriesBaseline.partial_mono',
        'SeriesBaseline.partial_le',
        'SeriesBaseline.comparison_bounded',
        'SeriesBaseline.fractions_converge',
      ]),
      timeout: const Timeout(Duration(minutes: 5)),
    );
  });
}
