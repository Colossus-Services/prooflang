// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'dart:convert';

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:test/test.dart';

/// `prooflang find --lean` (since 0.58.0): a Mathlib module searched as
/// `import-lean --all` imports it.
void main() {
  String? skip;
  try {
    hostMathlibLocator().locate();
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  test(
    'a Mathlib module is searched, each match with its Lean name',
    () async {
      final out = StringBuffer(), err = StringBuffer();
      final code = await runCli(
        [
          'find',
          '_ < _ → _ ≤ _',
          '--lean',
          'Mathlib.Order.Basic',
          '--format',
          'json',
        ],
        out: out,
        err: err,
      );
      expect(code, 0, reason: '$err');
      final json = jsonDecode('$out') as Map<String, Object?>;
      expect(json['lean'], 'Mathlib.Order.Basic');
      final matches = (json['matches'] as List).cast<Map<String, Object?>>();
      final names = {for (final m in matches) m['lean']};
      expect(names, contains('le_of_forall_lt_imp_le_of_dense'));
      final m = matches.firstWhere(
        (m) => m['lean'] == 'le_of_forall_lt_imp_le_of_dense',
      );
      // A Lean theorem is cited by its Lean name; it has no build of ours.
      expect(m['cite'], {'by': 'exact le_of_forall_lt_imp_le_of_dense'});
      expect(m.containsKey('lastBuild'), isFalse);
      expect(m.containsKey('file'), isFalse);
    },
    skip: skip,
    timeout: const Timeout(Duration(minutes: 10)),
  );
}
