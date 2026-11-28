// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:path/path.dart' as p;
import 'package:prooflang/src/lean/lean_messages.dart';
import 'package:prooflang/src/lean/toolchain.dart';
import 'package:test/test.dart';

/// Compiles `[exampleDir]/Baseline.lean` against the Mathlib [workspace]
/// and checks that each of [theorems] (full Lean names) uses only the
/// standard axioms. Shared by the Lean → ProofLang example tests, whose
/// baselines are plain Lean files outside any Lake package.
Future<void> expectBaselineCompilesWithStandardAxioms(
  String workspace,
  String exampleDir,
  List<String> theorems,
) async {
  final tmp = Directory.systemTemp.createTempSync('prooflang_baseline_');
  addTearDown(() => tmp.deleteSync(recursive: true));
  // Every Lean process runs in a directory with a `lean-toolchain` file:
  // elan picks the toolchain from it, so this works without an elan default
  // (as on CI). `lake` runs in the Mathlib workspace; the baseline is
  // compiled in its own folder, because `lean -o` needs the input inside the
  // working directory (it names the module from it).
  final env = await Process.run('lake', [
    'env',
    'printenv',
    'LEAN_PATH',
  ], workingDirectory: workspace);
  expect(env.exitCode, 0, reason: '${env.stdout}${env.stderr}');
  final leanPath = '${(env.stdout as String).trim()}:${tmp.path}';
  File(p.join(tmp.path, 'lean-toolchain'))
      .writeAsStringSync('${LeanToolchain.lean}\n');
  File('$exampleDir/Baseline.lean').copySync(p.join(tmp.path, 'Baseline.lean'));
  final compile = await Process.run(
    'lean',
    ['-o', 'Baseline.olean', 'Baseline.lean'],
    environment: {'LEAN_PATH': leanPath},
    workingDirectory: tmp.path,
  );
  expect(compile.exitCode, 0, reason: '${compile.stdout}${compile.stderr}');
  File(p.join(tmp.path, 'Check.lean')).writeAsStringSync(
    'import Baseline\n'
    '${theorems.map((t) => '#print axioms $t\n').join()}',
  );
  final audit = await Process.run(
    'lean',
    ['--json', 'Check.lean'],
    environment: {'LEAN_PATH': leanPath},
    workingDirectory: tmp.path,
  );
  expect(audit.exitCode, 0, reason: '${audit.stdout}${audit.stderr}');
  final reports = [
    for (final line in const LineSplitter().convert(audit.stdout as String))
      if (LeanMessage.tryParse(line) case final m?) ?parseAxiomReport(m.text),
  ];
  expect(reports, hasLength(theorems.length));
  for (final (_, axioms) in reports) {
    expect(
      axioms.toSet().difference({'propext', 'Classical.choice', 'Quot.sound'}),
      isEmpty,
    );
  }
}
