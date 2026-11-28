// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:prooflang/src/lean/mathlib_locator.dart';
import 'package:prooflang/src/lean/toolchain.dart';
import 'package:test/test.dart';

/// The Mathlib workspace template (`tool/mathlib-workspace/`, used by
/// `tool/setup_mathlib.sh` and CI) repeats the toolchain pins of
/// `lib/src/lean/toolchain.dart`; this keeps them in lockstep, so CI and a
/// fresh machine always set up the Mathlib ProofLang verifies against.
void main() {
  test('lean-toolchain matches the pin', () {
    expect(
      File('tool/mathlib-workspace/lean-toolchain').readAsStringSync().trim(),
      LeanToolchain.lean,
    );
  });

  test('lakefile requires the pinned Mathlib', () {
    final lakefile = File('tool/mathlib-workspace/lakefile.toml')
        .readAsStringSync();
    expect(lakefile, contains('rev = "${LeanToolchain.mathlibRev}"'));
    expect(lakefile, contains('git = "${LeanToolchain.mathlibGit}"'));
  });

  test('setup script and CI use the folder ProofLang looks in', () {
    final script = File('tool/setup_mathlib.sh').readAsStringSync();
    final ci = File('.github/workflows/ci.yml').readAsStringSync();
    expect(script, contains('prooflang/$mathlibCacheFolderName'));
    expect(ci, contains('prooflang/$mathlibCacheFolderName'));
  });
}
