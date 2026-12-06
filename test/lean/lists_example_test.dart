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

/// The lists example against real Lean and Mathlib
/// (`example/lean_to_prooflang/lists/COMPARISON.md`): ProofLang's `List`
/// matched on by its constructors, and a nested type with a parameter
/// through it (`Rose(α)` inside `List(Rose(α))`, since 0.59.0), the
/// tactic module and the automated one.
void main() {
  const dir = 'example/lean_to_prooflang/lists';
  String? workspace;
  String? skip;
  try {
    workspace = hostMathlibLocator().locate().workspace;
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  group('Lists example', skip: skip, () {
    test('both modules are kernel-verified by Lean', () async {
      final out = StringBuffer();
      final code = await runCli(['verify', dir], out: out, err: out);
      expect(code, 0, reason: '$out');
      // Since 0.68.0 the automated module's generic mutual pair too.
      expect('$out', contains('19 obligations: 19 verified, 0 failed, 0 open'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test(
      'the Lean baseline compiles and uses only standard axioms',
      () => expectBaselineCompilesWithStandardAxioms(workspace!, dir, [
        'ListsBaseline.len_double',
        'ListsBaseline.root_bump',
        'ListsBaseline.count_leaf',
        'ListsBaseline.size_pos',
        'ListsBaseline.size_bump',
        'ListsBaseline.sizes_bumps',
        'ListsBaseline.total_bump',
        'ListsBaseline.totals_bumps',
        'ListsBaseline.count_copy',
        'ListsBaseline.counts_copies',
      ]),
      timeout: const Timeout(Duration(minutes: 5)),
    );
  });
}
