// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';
import 'dart:isolate';

import 'package:path/path.dart' as p;

import '../process/compiled_scripts.dart';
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
/// Mathlib workspace — and parses its output. The exporter compiled is one of
/// [compiled], when given. [leanPath] is [leanPathOfWorkspace]'s, asked when not
/// given: an isolate has no other's [_leanPathCache].
Future<LeanExport> runLeanExporter({
  required String workspace,
  required String module,
  required List<String> declarations,
  bool values = false,
  LeanLauncher launcher = const LeanLauncher(),
  CompiledScripts? compiled,
  String? leanPath,
}) async {
  final script = await _exporterScript();
  // The output goes through a file: Lean's messages have standard output.
  final folder = Directory.systemTemp.createTempSync('prooflang_export_');
  try {
    final output = File(p.join(folder.path, 'export.json'));
    final arguments = [if (values) '--values', module, ...declarations];
    final path = leanPath ?? await leanPathOfWorkspace(workspace, launcher);
    _succeeded(
      await runLeanScript(
        script: script,
        modules: [module],
        calls: [_exportCall(output.path, arguments)],
        mainArguments: [output.path, ...arguments],
        leanPath: path,
        workingDirectory: workspace,
        launcher: launcher,
        compiled: compiled,
      ),
    );
    if (!output.existsSync()) {
      throw LeanExportError('the Lean exporter wrote no JSON');
    }
    return readLeanExport(output.path);
  } on ProcessException catch (e) {
    throw _notFound(e);
  } finally {
    folder.deleteSync(recursive: true);
  }
}

/// Exports every declaration of each of [modules] from one Lean process (since
/// 0.162.0), which loads what they import once, where a process each loads it
/// again: most of the time a small module takes. Each is written to a file of its
/// own in [folder]; those written are returned, by module, for [readLeanExport].
///
/// What is written is what [runLeanExporter] reads: nothing of it depends on the
/// other modules loaded. One that is missing could not be exported so, alone or
/// for another of them, as where two declare one name: it is left to
/// [runLeanExporter], which says why it fails if it does.
Future<Map<String, String>> exportLeanModules({
  required String workspace,
  required List<String> modules,
  required String folder,
  required String leanPath,
  LeanLauncher launcher = const LeanLauncher(),
  CompiledScripts? compiled,
}) async {
  final written = {for (final m in modules) m: p.join(folder, '$m.json')};
  final ProcessResult result;
  try {
    result = await runLeanScript(
      script: await _exporterScript(),
      modules: modules,
      calls: [
        for (final MapEntry(key: module, value: file) in written.entries)
          _exportCall(file, ['--values', module, '--all']),
      ],
      mainArguments: null,
      leanPath: leanPath,
      workingDirectory: workspace,
      launcher: launcher,
      compiled: compiled,
    );
  } on ProcessException catch (e) {
    throw _notFound(e);
  }
  return {
    for (final MapEntry(key: module, value: file) in written.entries)
      if (File(file).existsSync() &&
          (result.exitCode == 0 || _isWholeJson(file)))
        module: file,
  };
}

/// Whether [file] has a whole JSON value: Lean may have been stopped as it wrote.
/// For [exportLeanModules], when Lean fails.
bool _isWholeJson(String file) {
  try {
    jsonDecode(File(file).readAsStringSync());
    return true;
  } on FormatException {
    return false;
  }
}

/// What the exporter wrote to [file].
LeanExport readLeanExport(String file) => LeanExport.fromJson(
  jsonDecode(File(file).readAsStringSync()) as Map<String, Object?>,
);

/// The path of `ProofLangExport.lean`, or a [LeanExportError].
Future<String> _exporterScript() async {
  final script = await Isolate.resolvePackageUri(
    Uri.parse('package:prooflang/src/importer/ProofLangExport.lean'),
  );
  if (script == null) {
    throw LeanExportError('cannot locate ProofLangExport.lean in the package');
  }
  return script.toFilePath();
}

/// The Lean command that exports to [file] what [arguments] say. For
/// [runLeanScript].
String _exportCall(String file, List<String> arguments) =>
    'ProofLangExport.exportTo (← Lean.getEnv) '
    '${jsonEncode(file)} ${leanStrings(arguments)}';

/// The `LEAN_PATH` of each workspace asked about, by its path (since 0.161.0):
/// Lake takes as long to tell it as Lean to export a small module, and it does
/// not change while one command runs. For [leanPathOfWorkspace].
final _leanPathCache = <String, Future<String>>{};

/// The `LEAN_PATH` that Lake gives [workspace], asked once, or a
/// [LeanExportError].
Future<String> leanPathOfWorkspace(String workspace, LeanLauncher launcher) =>
    _leanPathCache[workspace] ??= _askLeanPath(workspace, launcher);

/// Asks Lake for the `LEAN_PATH` of [workspace]. Lake runs *inside* it: elan
/// picks the Lean version from the `lean-toolchain` file in the working
/// directory, so running from anywhere else would depend on (or fail without) a
/// default toolchain. A failure is not kept in [_leanPathCache]. For
/// [leanPathOfWorkspace].
Future<String> _askLeanPath(String workspace, LeanLauncher launcher) async {
  try {
    final result = await launcher.run('lake', [
      'env',
      'printenv',
      'LEAN_PATH',
    ], workingDirectory: workspace);
    return _succeeded(result).trim();
  } on ProcessException catch (e) {
    _leanPathCache.remove(workspace)?.ignore();
    throw _notFound(e);
  } on LeanExportError {
    _leanPathCache.remove(workspace)?.ignore();
    rethrow;
  }
}

/// What [e] says of a program that could not be started.
LeanExportError _notFound(ProcessException e) => LeanExportError(
  "'${e.executable}' was not found on PATH; install Lean with elan "
  '(https://lean-lang.org/install)',
);

/// What the process of [r] printed, or a [LeanExportError] when it failed. For
/// each of [runLeanExporter]'s processes.
String _succeeded(ProcessResult r) {
  if (r.exitCode == 0) return r.stdout as String;
  throw LeanExportError(
    'the Lean exporter failed (exit ${r.exitCode}):\n'
    '${(r.stderr as String).trim()}${(r.stdout as String).trim()}',
  );
}
