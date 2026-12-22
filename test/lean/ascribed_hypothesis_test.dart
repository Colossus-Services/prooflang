// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:test/test.dart';

/// What Lean checks of a hypothesis the generated code ascribes its type
/// (since 0.128.0). Before, `(StrongLT a b : Prop) → q` declared `StrongLT`,
/// `a` and `b` as propositions instead of assuming `StrongLT a b`, and a
/// false theorem was reported verified.
void main() {
  String? skip;
  try {
    hostMathlibLocator().locate();
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  /// Verifies a project of one module, [body] after `StrongLT`'s extern:
  /// the exit code and what was printed.
  Future<(int, String)> verify(String body) async {
    final tmp = Directory.systemTemp.createTempSync('prooflang_asc_');
    addTearDown(() => tmp.deleteSync(recursive: true));
    File('${tmp.path}/Asc.prooflang').writeAsStringSync('''
module Asc

import lean Mathlib.Order.Basic

extern StrongLT({ι: Type(u_1)}, {π: ι → Type(u_4)}, lt: (i: ι) → LT(π(i)), a: (i: ι) → π(i), b: (i: ι) → π(i)) → Prop = StrongLT from Mathlib.Order.Basic

$body''');
    final out = StringBuffer();
    final code = await runCli(['verify', tmp.path], out: out, err: out);
    return (code, '$out');
  }

  const params =
      'ι: Type(u_1), π: ι → Type(u_2), x: (i: ι) → LT(π(i)), '
      'a: (i: ι) → π(i), b: (i: ι) → π(i), c: (i: ι) → π(i)';

  group('an ascribed hypothesis', skip: skip, () {
    test('is assumed, so a proof can use it', () async {
      final (code, out) = await verify('''
theorem used($params): StrongLT(a, b) → StrongLT(b, c) → StrongLT(a, b)

proof used:
    by: exact fun h _ => h
''');
      expect(code, 0, reason: out);
      expect(out, contains('1 verified, 0 failed, 0 open'));
    }, timeout: const Timeout(Duration(minutes: 5)));

    // False: at ι = ℕ and π(i) = ℕ, let a, b and c be the constant
    // functions 0, 1 and 2. True of any three propositions, and this proof
    // proves that, which is what Lean was given before 0.128.0.
    test('is no binder: a false theorem does not verify', () async {
      final (code, out) = await verify('''
theorem collapse($params): StrongLT(a, b) → StrongLT(b, c) → a = b ∨ b = c ∨ a = c

proof collapse:
    by:
        intro _ p q _ r s
        by_cases hp : p <;> by_cases hr : r <;> by_cases hs : s <;> simp_all
''');
      expect(code, isNot(0), reason: out);
      expect(out, contains('0 verified, 1 failed, 0 open'));
    }, timeout: const Timeout(Duration(minutes: 5)));
  });
}
