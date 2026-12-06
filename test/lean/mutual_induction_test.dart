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

/// `strategy induction` on a mutual group generic in its parameters (since
/// 0.68.0) against real Lean: each arm's hypothesis passes the shared
/// variables on, with every argument explicit (`@counts_pos α ks`) when the
/// sibling takes one implicitly (an auto-bound `α`).
void main() {
  String? skip;
  try {
    hostMathlibLocator().locate();
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  /// The module, its theorems' leading binders [binders] (`α: Type, ` or
  /// empty, which auto-binds `α`).
  String source(String binders) =>
      '''
module M

inductive Rose(α: Type):
    node(label: α, kids: List(Rose(α)))

mutual definition count(α: Type, r: Rose(α)) → ℕ:
    match r:
        node(_, ks) ↦ counts(α, ks) + 1

mutual definition counts(α: Type, ks: List(Rose(α))) → ℕ:
    match ks:
        nil ↦ 0
        cons(r, rest) ↦ count(α, r) + counts(α, rest)

mutual theorem count_pos(${binders}r: Rose(α)): 0 < count(α, r)

mutual theorem counts_nonneg(${binders}ks: List(Rose(α))): 0 ≤ counts(α, ks)

proof count_pos: strategy induction(on = r)

proof counts_nonneg: strategy induction(on = ks)
''';

  group('mutual induction under shared variables', skip: skip, () {
    late Directory dir;
    setUp(() => dir = Directory.systemTemp.createTempSync('prooflang_mi_'));
    tearDown(() => dir.deleteSync(recursive: true));

    for (final (label, binders) in [
      ('explicit', 'α: Type, '),
      ('auto-bound (implicit)', ''),
    ]) {
      test('is verified by Lean, α $label', () async {
        File('${dir.path}/M.prooflang').writeAsStringSync(source(binders));
        final out = StringBuffer();
        final code = await runCli(['verify', dir.path], out: out, err: out);
        expect(code, 0, reason: '$out');
        expect('$out', contains('2 obligations: 2 verified'));
      }, timeout: const Timeout(Duration(minutes: 10)));
    }
  });
}
