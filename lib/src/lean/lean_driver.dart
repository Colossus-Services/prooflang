// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:async';
import 'dart:convert';
import 'dart:io';

import 'package:path/path.dart' as p;

import '../process/lean_launcher.dart';
import 'lean_codegen.dart';
import 'lean_messages.dart';
import 'lean_project.dart';
import 'verification.dart';

/// Runs Lean on generated modules.
///
/// Each module is compiled with one `lean --json -o … -i …` process, run in
/// the generated project with the `LEAN_PATH` that `lake env` reports. That
/// path is resolved once per build: starting Lake for every module would add
/// ~4 s each (measured), while `lean` itself loads the targeted imports in
/// ~1.5 s. The generated project remains an ordinary Lake project, so
/// `lake build` in it works too.
final class LeanDriver {
  final String projectDir;
  final Duration timeout;

  /// Starts the `lake` and `lean` processes.
  final LeanLauncher launcher;

  LeanDriver(
    this.projectDir, {
    this.timeout = const Duration(minutes: 10),
    this.launcher = const LeanLauncher(),
  });

  String? _leanPathResolved;

  /// The `LEAN_PATH` of the generated project (which includes Mathlib's
  /// build), resolved once from `lake env`.
  Future<String> leanPath() async {
    if (_leanPathResolved != null) return _leanPathResolved!;
    final ProcessResult r;
    try {
      r = await launcher.run('lake', [
        'env',
        'printenv',
        'LEAN_PATH',
      ], workingDirectory: projectDir);
    } on ProcessException {
      throw LeanSetupError(
        "'lake' was not found on PATH; install Lean with elan "
        '(https://lean-lang.org/install)',
      );
    }
    if (r.exitCode != 0) {
      throw LeanSetupError(
        "'lake env' failed in $projectDir:\n${r.stderr}${r.stdout}",
      );
    }
    return _leanPathResolved = (r.stdout as String).trim();
  }

  /// Absolute: Lean runs with the project as its working directory, so a
  /// relative path would be resolved against the project a second time.
  String oleanPathOf(LeanModuleOutput m) => p.join(
    p.absolute(projectDir),
    '.lake',
    'build',
    'lib',
    'lean',
    '${p.withoutExtension(m.path)}.olean',
  );

  /// Compiles one module. Its previous `.olean` is deleted first: Lean only
  /// writes one on success, and a stale one would let importers silently
  /// build against an old version of the module.
  Future<ModuleCompileResult> compile(LeanModuleOutput m) async {
    final leanPath = await this.leanPath();
    final olean = File(oleanPathOf(m));
    final ilean = File('${p.withoutExtension(olean.path)}.ilean');
    for (final f in [olean, ilean]) {
      if (f.existsSync()) f.deleteSync();
    }
    olean.parent.createSync(recursive: true);

    // No `-i` since 0.152.0: the `.ilean` it writes is an index of references
    // that only code editors read, and Lean builds it after checking, walking
    // every position of the file. A generated line may have millions of
    // characters (`AlgebraicGeometry.IsAffineOpen.fromSpec_app_self_apply`),
    // where that took over ten minutes after half a minute of checking. An
    // older version's is still deleted above, being stale.
    final process = await launcher.start(
      'lean',
      ['--json', '-o', olean.path, m.path],
      workingDirectory: projectDir,
      environment: {'LEAN_PATH': leanPath},
    );
    final stdoutDone = process.stdout
        .transform(utf8.decoder)
        .transform(const LineSplitter())
        .toList();
    final stderrDone = process.stderr.transform(utf8.decoder).join();
    var timedOut = false;
    final exitCode = await process.exitCode.timeout(
      timeout,
      onTimeout: () {
        timedOut = true;
        process.kill();
        return -1;
      },
    );
    final lines = await stdoutDone;
    final stderr = await stderrDone;
    final messages = <LeanMessage>[
      for (final l in lines) ?LeanMessage.tryParse(l),
    ];
    // Output Lean did not emit as JSON (a crash, a panic) must not be lost:
    // it becomes an error at the top of the file.
    final unparsed = [
      for (final l in lines)
        if (l.trim().isNotEmpty && LeanMessage.tryParse(l) == null) l,
      if (stderr.trim().isNotEmpty) stderr.trim(),
    ];
    if (unparsed.isNotEmpty && exitCode != 0) {
      messages.add(
        LeanMessage(
          severity: 'error',
          line: 1,
          column: 0,
          text: unparsed.join('\n'),
        ),
      );
    }
    return ModuleCompileResult(
      messages: messages,
      exitCode: exitCode,
      timedOut: timedOut,
    );
  }
}
