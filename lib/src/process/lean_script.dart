// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:path/path.dart' as p;

import 'lean_launcher.dart';

/// Runs one of ProofLang's Lean programs ([script], a file that imports only
/// `Lean`) on compiled [modules], loading what they share with it once (since
/// 0.150.1).
///
/// The script is compiled into a folder of its own, removed afterwards; a Lean
/// file that imports it and [modules] then runs the command [call], which reads
/// the modules from its own environment. `lean --run` with a `main` that loads
/// them (`importModules`) has the script's `Lean` loaded beside them: a compiled
/// file is mapped at one fixed address, so the second load of each is a private
/// copy, 1.5 GB and more in all.
///
/// The script's `main` with [mainArguments] must do the same work. It is run
/// only where a module declares a name `Lean` has as well: one environment
/// cannot hold both.
///
/// [leanPath] is the `LEAN_PATH` that finds [modules]. Lean runs in
/// [workingDirectory], whose `lean-toolchain` file picks its version.
Future<ProcessResult> runLeanScript({
  required String script,
  required List<String> modules,
  required String call,
  required List<String> mainArguments,
  required String leanPath,
  required String workingDirectory,
  LeanLauncher launcher = const LeanLauncher(),
}) async {
  Future<ProcessResult> lean(List<String> arguments, String path) =>
      launcher.run(
        'lean',
        arguments,
        workingDirectory: workingDirectory,
        environment: {'LEAN_PATH': path},
      );

  final scriptModule = p.basenameWithoutExtension(script);
  final folder = Directory.systemTemp.createTempSync('prooflang_lean_');
  try {
    final compiled = await lean([
      '-R',
      p.dirname(script),
      '-o',
      p.join(folder.path, '$scriptModule.olean'),
      script,
    ], leanPath);
    if (compiled.exitCode != 0) return compiled;
    final caller = File(p.join(folder.path, 'Call.lean'))
      ..writeAsStringSync(
        [
          'import $scriptModule',
          for (final m in modules) 'import $m',
          'run_cmd $call',
          '',
        ].join('\n'),
      );
    final result = await lean([
      '-R',
      folder.path,
      caller.path,
    ], [folder.path, leanPath].join(Platform.isWindows ? ';' : ':'));
    if (result.exitCode == 0 ||
        !'${result.stdout}${result.stderr}'.contains(_nameClash)) {
      return result;
    }
  } finally {
    folder.deleteSync(recursive: true);
  }
  return lean(['--run', script, ...mainArguments], leanPath);
}

/// What Lean says of an import whose module declares a name that another
/// imported one has. For [runLeanScript].
const _nameClash = 'environment already contains';

/// [strings] as a Lean list literal, for [runLeanScript]'s `call`: JSON's
/// escapes, as Dart writes them for names and paths, are Lean's too.
String leanStrings(Iterable<String> strings) =>
    '[${strings.map(jsonEncode).join(', ')}]';
