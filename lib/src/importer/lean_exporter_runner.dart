// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';
import 'dart:isolate';

import 'package:path/path.dart' as p;

import '../process/lean_launcher.dart';
import '../process/lean_script.dart';
import 'lean_export.dart';

/// A failure to run the Lean-side exporter (as opposed to a declaration the
/// converter cannot import, which is an `ImportProblem`).
final class LeanExportError implements Exception {
  final String message;

  LeanExportError(this.message);

  @override
  String toString() => message;
}

/// Runs `ProofLangExport.lean` (shipped next to this file) inside a Lake
/// [workspace] that can import [module] — for Mathlib modules, the shared
/// Mathlib workspace — and parses its output.
Future<LeanExport> runLeanExporter({
  required String workspace,
  required String module,
  required List<String> declarations,
  bool values = false,
  LeanLauncher launcher = const LeanLauncher(),
}) async {
  final script = await Isolate.resolvePackageUri(
    Uri.parse('package:prooflang/src/importer/ProofLangExport.lean'),
  );
  if (script == null) {
    throw LeanExportError('cannot locate ProofLangExport.lean in the package');
  }
  // The output goes through a file: Lean's messages have standard output.
  final folder = Directory.systemTemp.createTempSync('prooflang_export_');
  try {
    final output = File(p.join(folder.path, 'export.json'));
    final arguments = [if (values) '--values', module, ...declarations];
    // Run *inside* the workspace: elan picks the Lean version from the
    // `lean-toolchain` file in the working directory, so running from
    // anywhere else would depend on (or fail without) a default toolchain.
    final path = _succeeded(
      await launcher.run('lake', [
        'env',
        'printenv',
        'LEAN_PATH',
      ], workingDirectory: workspace),
    );
    _succeeded(
      await runLeanScript(
        script: script.toFilePath(),
        modules: [module],
        call:
            'ProofLangExport.exportTo (← Lean.getEnv) '
            '${jsonEncode(output.path)} ${leanStrings(arguments)}',
        mainArguments: [output.path, ...arguments],
        leanPath: path.trim(),
        workingDirectory: workspace,
        launcher: launcher,
      ),
    );
    if (!output.existsSync()) {
      throw LeanExportError('the Lean exporter wrote no JSON');
    }
    return LeanExport.fromJson(
      jsonDecode(output.readAsStringSync()) as Map<String, Object?>,
    );
  } on ProcessException catch (e) {
    throw LeanExportError(
      "'${e.executable}' was not found on PATH; install Lean with elan "
      '(https://lean-lang.org/install)',
    );
  } finally {
    folder.deleteSync(recursive: true);
  }
}

/// What the process of [r] printed, or a [LeanExportError] when it failed. For
/// each of [runLeanExporter]'s processes.
String _succeeded(ProcessResult r) {
  if (r.exitCode == 0) return r.stdout as String;
  throw LeanExportError(
    'the Lean exporter failed (exit ${r.exitCode}):\n'
    '${(r.stderr as String).trim()}${(r.stdout as String).trim()}',
  );
}
