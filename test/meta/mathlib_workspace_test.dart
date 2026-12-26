// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:test/test.dart';

/// CI sets up its Mathlib with `prooflang setup-mathlib`, the command users
/// run, so every CI run also tests it end to end (with the real Lake). The
/// workspace it writes comes from the toolchain pins
/// (`test/lean/mathlib_setup_test.dart`), so CI and a fresh machine always
/// get the Mathlib ProofLang verifies against.
void main() {
  test('CI installs Mathlib with the setup-mathlib command', () {
    final ci = File('.github/workflows/ci.yml').readAsStringSync();
    // The action that every job running Lean sets it up with.
    final setupLean = File('.github/actions/setup-lean/action.yml');
    expect(ci, contains('uses: ./.github/actions/setup-lean'));
    expect(
      setupLean.readAsStringSync(),
      contains('bin/prooflang.dart setup-mathlib'),
    );
    expect(ci, isNot(contains('setup_mathlib.sh')));
  });
}
