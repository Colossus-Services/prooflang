// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:collection';
import 'dart:io';
import 'dart:isolate';

import 'package:meta/meta.dart';
import 'package:path/path.dart' as p;

import '../diagnostics/diagnostic_renderer.dart';
import '../importer/ir_to_prooflang.dart';
import '../importer/lean_export.dart';
import '../importer/lean_exporter_runner.dart';
import '../importer/lean_to_ir.dart';
import '../lean/toolchain.dart';
import '../process/compiled_scripts.dart';
import '../process/lean_launcher.dart';
import 'import_command.dart';

/// One Lean module to import, for [importLeanModule]. Only values an isolate can
/// be sent.
@immutable
final class ModuleImportRequest {
  final String leanModule;

  /// The ProofLang module's name.
  final String module;

  /// The declarations to import, or `--all`, the module's own.
  final List<String> declarations;

  /// The file to write, or null to return the source as the output.
  final String? output;

  final String workspace;

  /// What [leanPathOfWorkspace] gives for [workspace], when known already.
  final String? leanPath;
  final LeanLauncher launcher;
  final CompiledScripts? compiled;

  const ModuleImportRequest({
    required this.leanModule,
    required this.module,
    required this.declarations,
    required this.output,
    required this.workspace,
    required this.launcher,
    this.leanPath,
    this.compiled,
  });

  /// Whether the whole module is imported: what does not read back is then left
  /// out, not an error.
  bool get isBulk => declarations.length == 1 && declarations.single == '--all';
}

/// What an import said: on the standard output, [out], and the standard error,
/// [err].
typedef ModuleImportResult = ({bool ok, String out, String err});

/// Imports one Lean module as [request] says and writes it, once what is printed
/// means what was imported.
Future<ModuleImportResult> importLeanModule(ModuleImportRequest request) async {
  final out = StringBuffer();
  final err = StringBuffer();
  ModuleImportResult result({required bool ok}) =>
      (ok: ok, out: '$out', err: '$err');

  ImportedModule imported;
  final LeanExport export;
  try {
    export = await runLeanExporter(
      workspace: request.workspace,
      module: request.leanModule,
      declarations: request.declarations,
      // Definition bodies, so definitions import as definitions.
      values: true,
      launcher: request.launcher,
      compiled: request.compiled,
      leanPath: request.leanPath,
    );
    imported = LeanToIr(export, module: request.module).convert();
  } on LeanExportError catch (e) {
    err.writeln('prooflang: $e');
    return result(ok: false);
  }

  List<String> commentOf(ImportedModule m) => [
    'Imported by `prooflang import-lean` from the Lean module '
        '${request.leanModule}:',
    for (final MapEntry(:key, :value) in m.origins.entries)
      '  ${key.name} ← $value',
    'Mathlib ${LeanToolchain.mathlibRev}. Statements are converted from '
        "Lean's elaborated terms; proofs cite the originals.",
  ];

  ImportOutcome outcome;
  try {
    // A bulk import keeps what checks: the declarations whose printed form
    // does not mean what was imported (and their dependents) are dropped
    // and reported, and the rest is checked again.
    outcome = checkedImport(
      imported,
      commentOf: commentOf,
      bulk: request.isBulk,
      reconvert: (opaque) => LeanToIr(
        export,
        module: request.module,
        opaqueDefinitions: opaque,
      ).convert(),
    );
    imported = outcome.imported;
  } on UnprintableIrError catch (e) {
    // The converter reports what it cannot express; this is the backstop
    // for anything it let through.
    err.writeln('prooflang: cannot write the import: ${e.message}');
    return result(ok: false);
  }
  // After checking, so declarations a bulk import dropped are included.
  for (final problem in imported.problems) {
    err.writeln('warning: not imported: $problem');
  }
  if (outcome.diagnostics.isNotEmpty) {
    err.write(const TextDiagnosticRenderer().renderAll(outcome.diagnostics));
  }
  if (outcome.mismatches.isNotEmpty) {
    err.writeln(
      'prooflang: internal error: the printed ProofLang does not mean what '
      'was imported (${outcome.mismatches.join(', ')}); nothing written',
    );
    // Show what was printed, so the mismatch can be diagnosed.
    err.writeln('The printed ProofLang was:');
    err.write(outcome.source);
    return result(ok: false);
  }
  if (!outcome.ok) {
    err.writeln('prooflang: nothing could be imported');
    return result(ok: false);
  }
  final output = request.output;
  if (output == null) {
    out.write(outcome.source);
  } else {
    File(output).writeAsStringSync(outcome.source);
    out.writeln(
      'Imported ${imported.theorems.length} theorem(s), '
      '${imported.definitions.length} definition(s) and '
      '${imported.externs.length} extern(s) into $output '
      '(self-check: meanings match).',
    );
  }
  return result(ok: true);
}

/// Imports many modules in one run (since 0.161.0), [jobs] at a time, each in an
/// isolate of its own, which shares the program's compiled code with the others.
/// [done] is given each as it ends, in that order; one that fails stops no other.
/// Each has its own Lean process, as alone: what Lean says of a module may depend
/// on what else its environment holds.
///
/// [run] imports one, for the tests.
Future<void> importLeanModules(
  List<ModuleImportRequest> requests, {
  required int jobs,
  required void Function(ModuleImportRequest request, ModuleImportResult result)
  done,
  Future<ModuleImportResult> Function(ModuleImportRequest request) run =
      _importInIsolate,
}) async {
  final waiting = Queue.of(requests);
  Future<void> worker() async {
    while (waiting.isNotEmpty) {
      final request = waiting.removeFirst();
      ModuleImportResult result;
      try {
        result = await run(request);
      } on Object catch (e) {
        // An error of ProofLang's own, in one module: the others go on.
        result = (ok: false, out: '', err: 'prooflang: internal error: $e\n');
      }
      done(request, result);
    }
  }

  await Future.wait([for (var i = 0; i < jobs; i++) worker()]);
}

/// [importLeanModule] in an isolate of its own. For [importLeanModules].
Future<ModuleImportResult> _importInIsolate(ModuleImportRequest request) =>
    Isolate.run(() => importLeanModule(request));

/// The file the ProofLang module [module] has under [folder], by ProofLang's
/// rule for a project's sources: `A.B` is `A/B.prooflang`.
String fileOfModule(String folder, String module) =>
    '${p.joinAll([folder, ...module.split('.')])}.prooflang';
