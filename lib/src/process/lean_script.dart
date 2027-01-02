// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:path/path.dart' as p;

import 'compiled_scripts.dart';
import 'lean_launcher.dart';

/// Runs one of ProofLang's Lean programs ([script], a file that imports only
/// `Lean`) on compiled [modules], loading what they share with it once (since
/// 0.150.1).
///
/// The script is compiled into a folder of its own, removed afterwards, unless it
/// is among the [compiled] ones, where it is then kept (since 0.161.0); a Lean
/// file that imports it and [modules] then runs the commands [calls], which read
/// the modules from its own environment: one that fails stops no other. `lean --run` with a `main` that loads
/// them (`importModules`) has the script's `Lean` loaded beside them: a compiled
/// file is mapped at one fixed address, so the second load of each is a private
/// copy, 1.5 GB and more in all.
///
/// The script's `main` with [mainArguments] must do the same work. It is run
/// only where a module declares a name `Lean` has as well: one environment
/// cannot hold both. Without them that failure is returned.
///
/// [leanPath] is the `LEAN_PATH` that finds [modules]. Lean runs in
/// [workingDirectory], whose `lean-toolchain` file picks its version.
Future<ProcessResult> runLeanScript({
  required String script,
  required List<String> modules,
  required List<String> calls,
  required List<String>? mainArguments,
  required String leanPath,
  required String workingDirectory,
  LeanLauncher launcher = const LeanLauncher(),
  CompiledScripts? compiled,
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
    final caller = File(p.join(folder.path, 'Call.lean'))
      ..writeAsStringSync(
        [
          'import $scriptModule',
          for (final m in modules) 'import $m',
          for (final call in calls) 'run_cmd $call',
          '',
        ].join('\n'),
      );
    // Runs it with the script compiled in [scriptFolder].
    Future<ProcessResult> callWith(String scriptFolder) => lean([
      '-R',
      folder.path,
      caller.path,
    ], [scriptFolder, leanPath].join(Platform.isWindows ? ';' : ':'));

    ProcessResult? result;
    if (compiled?.find(script, workingDirectory) case final kept?) {
      result = await callWith(kept);
      // Lean names a compiled file it cannot read: one of another version, where
      // elan was told to use one that `lean-toolchain` does not say.
      if (result.exitCode != 0 &&
          '${result.stdout}${result.stderr}'.contains(
            CompiledScripts.oleanIn(kept, script),
          )) {
        result = null;
      }
    }
    if (result == null) {
      final compilation = await lean([
        '-R',
        p.dirname(script),
        '-o',
        CompiledScripts.oleanIn(folder.path, script),
        script,
      ], leanPath);
      if (compilation.exitCode != 0) return compilation;
      compiled?.keep(script, workingDirectory, folder.path);
      result = await callWith(folder.path);
    }
    if (result.exitCode == 0 ||
        mainArguments == null ||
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

/// [strings] as a Lean list literal, for [runLeanScript]'s `calls`: JSON's
/// escapes, as Dart writes them for names and paths, are Lean's too.
String leanStrings(Iterable<String> strings) =>
    '[${strings.map(jsonEncode).join(', ')}]';
