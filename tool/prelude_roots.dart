// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// Prints the Lean constants ProofLang's standard library maps to, one per
/// line, and (with `--imports`) the Lean modules defining them: the roots
/// of the library pins (`tool/pin_library.dart`).
library;

import 'package:prooflang/src/std/prelude.dart';

void main(List<String> args) {
  if (args.contains('--imports')) {
    final imports = {for (final e in Prelude.entries) ...e.leanImports};
    for (final i in imports.toList()..sort()) {
      print(i);
    }
    return;
  }
  const core = {
    'ℕ': 'Nat',
    'ℤ': 'Int',
    'ℚ': 'Rat',
    'ℝ': 'Real',
    'ℂ': 'Complex',
  };
  final names = {
    for (final e in Prelude.entries)
      // Notation is not a constant (`∅`, `·`): only dotted identifiers.
      if (RegExp(r'^[A-Za-z][A-Za-z0-9_.]*$')
          .hasMatch(core[e.leanName] ?? e.leanName))
        core[e.leanName] ?? e.leanName,
  };
  for (final n in names.toList()..sort()) {
    print(n);
  }
}
