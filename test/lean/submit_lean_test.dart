// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'dart:io';

import 'package:path/path.dart' as p;
import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:test/test.dart';

/// `prooflang submit --by` checked by Lean (since 0.51.0): the tactics
/// themselves, so a wrong block is refused and a right one is applied.
void main() {
  String? skip;
  try {
    hostMathlibLocator().locate();
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  test(
    'a wrong by: block is refused, a right one applied',
    () async {
      final tmp = Directory.systemTemp.createTempSync('prooflang_submit_lean_');
      addTearDown(() => tmp.deleteSync(recursive: true));
      final module = File(p.join(tmp.path, 'M.prooflang'))
        ..writeAsStringSync(
          'module M\n\ntheorem t(a, b ∈ ℕ, h: a ≤ b): a < b + 1\n',
        );
      Future<(int, String)> submit(String by, {bool apply = false}) async {
        final out = StringBuffer();
        final code = await runCli(
          ['submit', 'M.t', tmp.path, '--by', by, if (apply) '--apply'],
          out: out,
          err: out,
        );
        return (code, '$out');
      }

      // Natively the prover would prove the statement anyway; Lean checks
      // the tactics.
      final (wrong, why) = await submit('exact Nat.zero_le _');
      expect(wrong, isNot(0));
      expect(why, contains('not verified'));
      expect(module.readAsStringSync(), isNot(contains('proof t')));

      final (right, out) = await submit('omega', apply: true);
      expect(right, 0, reason: out);
      expect(
        module.readAsStringSync(),
        contains('proof t:\n    by:\n        omega'),
      );
    },
    skip: skip,
    timeout: const Timeout(Duration(minutes: 10)),
  );
}
