// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:io';

import 'package:args/command_runner.dart';
import 'package:path/path.dart' as p;

import '../importer/lean_exporter_runner.dart';
import '../lean/lean_project.dart';
import '../syntax/lexer.dart';
import 'lean_commands.dart';
import 'module_import.dart';

/// `prooflang import-lean <Lean.Module> --decl <name>... [-o file]`, and (since
/// 0.161.0) `prooflang import-lean <Lean.Module>... --all --output-dir <folder>`.
final class ImportLeanCommand extends Command<bool> {
  final StringSink out;
  final StringSink err;

  @override
  final name = 'import-lean';

  @override
  final description =
      'Import Lean theorems and definitions as ProofLang (statements '
      'converted, proofs cite the original).';

  ImportLeanCommand(this.out, this.err) {
    argParser
      ..addMultiOption(
        'decl',
        abbr: 'd',
        help: 'A Lean theorem or definition to import (repeatable).',
      )
      ..addFlag(
        'all',
        negatable: false,
        help:
            'Import every theorem and definition the module itself declares '
            '(those that cannot be converted are reported and skipped).',
      )
      ..addOption('output', abbr: 'o', help: 'Write to this file.')
      ..addOption(
        'output-dir',
        help:
            'Write each of the modules given under this folder: Mathlib.A.B to '
            'Imported/Mathlib/A/B.prooflang, the ProofLang module '
            'Imported.Mathlib.A.B.',
      )
      ..addOption(
        'jobs',
        abbr: 'j',
        defaultsTo: '1',
        help:
            'With --output-dir, how many modules to import at once. One Lean '
            'process, of 3 GB or more, exports them, 32 at a time.',
      )
      ..addOption(
        'module',
        help:
            'The ProofLang module name (default: from --output, else '
            'Imported). With --output-dir, what the names begin with.',
      )
      ..addOption(
        'lean-packages',
        help: 'A .lake/packages directory holding a built Mathlib.',
      );
  }

  @override
  String get invocation =>
      'prooflang import-lean <Lean.Module> (--decl <name>... | --all) '
      '[-o file.prooflang]\n'
      '       prooflang import-lean <Lean.Module>... --all '
      '--output-dir <folder> [-j <count>]';

  @override
  Future<bool> run() async {
    final rest = argResults!.rest;
    final folder = argResults!['output-dir'] as String?;
    if (folder == null && rest.length != 1) {
      usageException(
        'Give exactly one Lean module, or --output-dir to import more.',
      );
    }
    if (rest.isEmpty) usageException('Give the Lean modules to import.');
    final all = argResults!['all'] as bool;
    final declNames = argResults!['decl'] as List<String>;
    if (all == declNames.isNotEmpty) {
      usageException('Give either --decl (one or more) or --all.');
    }
    final output = argResults!['output'] as String?;
    if (folder != null && (!all || output != null)) {
      usageException('--output-dir goes with --all, and without --output.');
    }
    final jobs = int.tryParse(argResults!['jobs'] as String) ?? 0;
    if (jobs < 1) usageException('--jobs must be a positive number.');
    final module = _moduleName(argResults!['module'] as String?, output);
    if (module == null) {
      usageException('--module must be a ProofLang module name.');
    }

    final String workspace;
    try {
      final location = hostMathlibLocator().locate(
        flag: argResults!['lean-packages'] as String?,
      );
      workspace = location.workspace;
    } on LeanSetupError catch (e) {
      err.writeln('prooflang: $e');
      return false;
    }

    if (folder != null) {
      return _runMany(rest.toSet(), folder, module, workspace, jobs);
    }
    final result = await importLeanModule(
      ModuleImportRequest(
        leanModule: rest.single,
        module: module,
        // `--all` is passed through: the exporter lists the module's own
        // declarations.
        declarations: all ? const ['--all'] : declNames,
        output: output,
        workspace: workspace,
        launcher: leanLauncherFor(this),
        compiled: hostCompiledScripts(),
      ),
    );
    out.write(result.out);
    err.write(result.err);
    return result.ok;
  }

  /// Imports each of [leanModules] under [folder], its name after [prefix],
  /// [jobs] at once, and says what came of each as it ends, then of them all.
  /// Whether every one was imported. For [run], with `--output-dir`.
  Future<bool> _runMany(
    Set<String> leanModules,
    String folder,
    String prefix,
    String workspace,
    int jobs,
  ) async {
    final launcher = leanLauncherFor(this);
    final String leanPath;
    try {
      leanPath = await leanPathOfWorkspace(workspace, launcher);
    } on LeanExportError catch (e) {
      err.writeln('prooflang: $e');
      return false;
    }
    final requests = <ModuleImportRequest>[];
    var failed = 0;
    for (final lean in leanModules) {
      final module = '$prefix.$lean';
      if (!module.split('.').every(isProofLangIdentifier)) {
        err.writeln('prooflang: $lean: $module is no ProofLang module name');
        failed++;
        continue;
      }
      final file = fileOfModule(folder, module);
      Directory(p.dirname(file)).createSync(recursive: true);
      requests.add(
        ModuleImportRequest(
          leanModule: lean,
          module: module,
          declarations: const ['--all'],
          output: file,
          workspace: workspace,
          leanPath: leanPath,
          launcher: launcher,
          compiled: hostCompiledScripts(),
        ),
      );
    }
    await importLeanModules(
      requests,
      jobs: jobs,
      done: (request, result) {
        // Each line that is about one module says which.
        out.write(_prefixed(request.leanModule, result.out));
        err.write(_prefixed(request.leanModule, result.err));
        if (!result.ok) failed++;
      },
    );
    out.writeln(
      'Imported ${leanModules.length - failed} of ${leanModules.length} '
      'module(s) into $folder.',
    );
    return failed == 0;
  }

  /// The lines of [text], those that begin one of its messages after [module].
  /// For [_runMany].
  static String _prefixed(String module, String text) => [
    for (final line in text.split('\n'))
      line.isEmpty || line.startsWith(' ') ? line : '$module: $line',
  ].join('\n');

  /// [explicit], else the output file's stem, else `Imported` — if it is a
  /// valid ProofLang module name.
  static String? _moduleName(String? explicit, String? output) {
    String name;
    if (explicit != null) {
      name = explicit;
    } else if (output != null) {
      final file = output.split(Platform.pathSeparator).last;
      name = file.endsWith('.prooflang')
          ? file.substring(0, file.length - '.prooflang'.length)
          : file;
    } else {
      name = 'Imported';
    }
    return name.split('.').every(isProofLangIdentifier) ? name : null;
  }
}
