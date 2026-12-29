// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';
import 'dart:isolate';

import '../process/lean_launcher.dart';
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
  final ProcessResult r;
  try {
    // Run *inside* the workspace: elan picks the Lean version from the
    // `lean-toolchain` file in the working directory, so running from
    // anywhere else would depend on (or fail without) a default toolchain.
    r = await launcher.run('lake', [
      'env',
      'lean',
      '--run',
      script.toFilePath(),
      if (values) '--values',
      module,
      ...declarations,
    ], workingDirectory: workspace);
  } on ProcessException {
    throw LeanExportError(
      "'lake' was not found on PATH; install Lean with elan "
      '(https://lean-lang.org/install)',
    );
  }
  if (r.exitCode != 0) {
    throw LeanExportError(
      'the Lean exporter failed (exit ${r.exitCode}):\n'
      '${(r.stderr as String).trim()}${(r.stdout as String).trim()}',
    );
  }
  final lines = const LineSplitter()
      .convert(r.stdout as String)
      .where((l) => l.trim().startsWith('{'))
      .toList();
  if (lines.isEmpty) {
    throw LeanExportError('the Lean exporter printed no JSON:\n${r.stdout}');
  }
  return LeanExport.fromJson(jsonDecode(lines.last) as Map<String, Object?>);
}
