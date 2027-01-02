// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'dart:io';

import 'package:path/path.dart' as p;
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:prooflang/src/types/definition_equations.dart';
import 'package:test/test.dart';

/// Lean checks each of [definitionEquations] (since 0.160.0): its left side is
/// its right one by definition, whatever the unknowns are, which the checker
/// takes for granted.
void main() {
  final String workspace;
  try {
    workspace = hostMathlibLocator().locate().workspace;
  } on LeanSetupError catch (e) {
    test(
      'the equations',
      () {},
      skip: 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}',
    );
    return;
  }

  /// The command that checks one equation: both sides elaborated, every unknown
  /// of either made a variable, and the two compared with nothing left to solve.
  const command = '''
import Mathlib
open Lean Meta Elab Term Command

elab "#equation " left:term " ⇒ " right:term : command => liftTermElabM do
  let l ← elabTerm left none
  let r ← elabTerm right none
  let pair ← abstractMVars
    (mkApp2 (mkConst `pair) (← instantiateMVars l) (← instantiateMVars r))
  lambdaTelescope pair.expr fun _ body => do
    let #[l, r] := body.getAppArgs | throwError "no pair"
    unless ← withTransparency .default
        (isDefEq (← inferType l) (← inferType r)) do
      throwError "the types differ"
    unless ← withTransparency .default (isDefEq l r) do
      throwError "{l}\\nis not by definition{indentExpr r}"
''';

  /// [equation] as Lean reads it: `(Name a b)` is `(@Name a b)`, and so is the
  /// instance `[Name a b]`.
  String lean(String equation) => equation
      .replaceAll('[', '(')
      .replaceAll(']', ')')
      .replaceAllMapped(
        RegExp(r'(^|[\s(])([^\s()?_⇒][^\s()]*)'),
        (m) => '${m[1]}@${m[2]}',
      );

  test('the equations hold by definition', () async {
    final folder = Directory.systemTemp.createTempSync('prooflang_equations_');
    addTearDown(() => folder.deleteSync(recursive: true));
    // The last is false, so that the command is known to tell.
    const wrong = '(Sum.elim _ _ _ ?f ?g (Sum.inl _ _ ?a)) ⇒ (?g ?a)';
    final equations = [...definitionEquations, wrong];
    final firstLine = '\n'.allMatches(command).length + 1;
    final file = File(p.join(folder.path, 'Equations.lean'))
      ..writeAsStringSync(
        command + [for (final e in equations) '#equation ${lean(e)}\n'].join(),
      );
    final result = await Process.run('lake', [
      'env',
      'lean',
      file.path,
    ], workingDirectory: workspace);
    final failed = {
      for (final m in RegExp(
        r'Equations\.lean:(\d+):\d+: error',
      ).allMatches('${result.stdout}${result.stderr}'))
        int.parse(m[1]!) - firstLine,
    };
    expect(
      [for (final i in failed) equations[i]],
      [wrong],
      reason: '${result.stdout}${result.stderr}',
    );
  }, timeout: const Timeout(Duration(minutes: 10)));
}
