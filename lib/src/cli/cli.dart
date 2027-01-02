// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:args/command_runner.dart';
import 'package:path/path.dart' as p;

import '../ast/ast_dump.dart';
import '../diagnostics/diagnostic.dart';
import '../diagnostics/diagnostic_renderer.dart';
import '../ir/ir_json.dart';
import '../process/lean_launcher.dart';
import '../semantics/compilation.dart';
import '../semantics/project.dart';
import '../source/source_file.dart';
import '../syntax/lexer.dart';
import '../syntax/parser.dart';
import '../version.dart';
import 'agent_commands.dart';
import 'certificate_command.dart';
import 'import_lean_command.dart';
import 'inspect_formats.dart';
import 'lean_commands.dart';
import 'setup_mathlib_command.dart';

/// The phases `check` runs in this release. Later releases extend the list
/// (Lean compilation, kernel verification) rather than adding commands.
const checkedPhases = ['parse', 'semantic', 'type'];

/// Runs the `prooflang` command line and returns the process exit code:
/// 0 on success, 1 when the input has errors, 64 on a usage error.
///
/// [out] and [err] default to stdout/stderr; tests pass buffers.
Future<int> runCli(
  List<String> arguments, {
  StringSink? out,
  StringSink? err,
}) async {
  final o = out ?? stdout;
  final e = err ?? stderr;
  final runner =
      CommandRunner<bool>(
          'prooflang',
          'ProofLang $prooflangVersion — formal mathematics compiled to Lean 4.',
        )
        ..argParser.addFlag(
          'version',
          negatable: false,
          help: 'Print the ProofLang version.',
        )
        ..argParser.addFlag(
          'nice',
          negatable: false,
          help:
              'Run Lean at a lower CPU priority, so other programs stay '
              'responsive (macOS and Linux, through `nice`; elsewhere a '
              'warning, and Lean runs as usual).',
        )
        ..addCommand(CheckCommand(o, e))
        ..addCommand(InspectCommand(o, e))
        ..addCommand(BuildCommand(o, e, strict: false))
        ..addCommand(BuildCommand(o, e, strict: true))
        ..addCommand(CompileCommand(o, e))
        ..addCommand(ExportLeanCommand(o, e))
        ..addCommand(ExplainCommand(o, e))
        ..addCommand(ImportLeanCommand(o, e))
        ..addCommand(CheckCertificateCommand(o, e))
        ..addCommand(SetupMathlibCommand(o, e))
        ..addCommand(ObligationsCommand(o, e))
        ..addCommand(FindCommand(o, e))
        ..addCommand(SubmitCommand(o, e));
  try {
    final top = runner.parse(arguments);
    if (top['version'] == true) {
      o.writeln('prooflang $prooflangVersion');
      return 0;
    }
    if (top.flag('nice') && !const LeanLauncher(nice: true).canLowerPriority) {
      e.writeln(
        'warning: --nice has no effect: there is no `nice` program here; '
        'Lean runs at the usual priority',
      );
    }
    final ok = await runner.runCommand(top);
    return ok == false ? 1 : 0;
  } on UsageException catch (ex) {
    e
      ..writeln(ex.message)
      ..writeln()
      ..writeln(ex.usage);
    return 64;
  } on FormatException catch (ex) {
    e.writeln('prooflang: ${ex.message}');
    return 1;
  }
}

/// Reads sources from the file system for the module loader.
final class FileSourceProvider implements SourceProvider {
  const FileSourceProvider();

  @override
  String? read(String path) {
    final f = File(path);
    return f.existsSync() ? f.readAsStringSync() : null;
  }
}

/// The project a path belongs to: the nearest enclosing directory with a
/// `prooflang.toml`, or — for loose files — the directory itself.
({String root, ProjectConfig? config}) findProject(String path) {
  final start = FileSystemEntity.isDirectorySync(path)
      ? p.normalize(path)
      : p.dirname(p.normalize(path));
  var dir = p.absolute(start);
  while (true) {
    final toml = File(p.join(dir, 'prooflang.toml'));
    if (toml.existsSync()) {
      final config = ProjectConfig.parse(
        toml.readAsStringSync(),
        defaultName: p.basename(dir),
      );
      return (root: p.relative(dir), config: config);
    }
    final parent = p.dirname(dir);
    if (parent == dir) return (root: start, config: null);
    dir = parent;
  }
}

/// Shared helpers for commands that read `.prooflang` sources.
abstract base class SourceCommand extends Command<bool> {
  final StringSink out;
  final StringSink err;

  SourceCommand(this.out, this.err);

  /// Expands the given paths: files as-is, directories recursively to their
  /// `.prooflang` files, in sorted order so output is deterministic.
  List<String>? collectSources(List<String> paths) {
    final files = <String>[];
    for (final path in paths) {
      final type = FileSystemEntity.typeSync(path);
      if (type == FileSystemEntityType.directory) {
        final found =
            Directory(path)
                .listSync(recursive: true)
                .whereType<File>()
                .where((f) => f.path.endsWith('.prooflang'))
                .map((f) => p.normalize(f.path))
                .toList()
              ..sort();
        files.addAll(found);
      } else if (type == FileSystemEntityType.file) {
        files.add(p.normalize(path));
      } else {
        err.writeln('prooflang: no such file or directory: $path');
        return null;
      }
    }
    return files;
  }

  /// Compiles [files], grouped by the project each belongs to.
  List<Compilation> compileAll(List<String> files) {
    final groups = <String, (ProjectConfig?, List<String>)>{};
    for (final f in files) {
      final (:root, :config) = findProject(f);
      groups.putIfAbsent(root, () => (config, [])).$2.add(f);
    }
    return [
      for (final MapEntry(key: root, value: (config, entries))
          in groups.entries)
        Compilation.run(
          const FileSourceProvider(),
          root: root,
          config: config,
          entryPaths: entries,
        ),
    ];
  }
}

/// `prooflang check <file|dir>…` — runs every implemented phase (parse,
/// semantic analysis, type checking) and reports diagnostics, each labelled
/// with its phase.
final class CheckCommand extends SourceCommand {
  @override
  final name = 'check';

  @override
  final description = 'Check ProofLang sources: ${checkedPhases.join(', ')}.';

  CheckCommand(super.out, super.err) {
    argParser
      ..addOption(
        'format',
        allowed: ['text', 'json'],
        defaultsTo: 'text',
        help: 'Diagnostic output format.',
      )
      ..addFlag(
        'info',
        defaultsTo: false,
        help:
            'Also print informational diagnostics (open obligations, types '
            'deferred to Lean).',
      );
  }

  @override
  String get invocation => 'prooflang check <file-or-directory>...';

  @override
  Future<bool> run() async {
    final paths = argResults!.rest;
    if (paths.isEmpty) usageException('Give at least one file or directory.');
    final files = collectSources(paths);
    if (files == null) return false;
    final showInfo = argResults!['info'] as bool;

    final compilations = compileAll(files);
    final modules = [for (final c in compilations) ...c.graph.modules];
    final all = [
      for (final c in compilations)
        for (final d in c.diagnostics)
          if (showInfo || d.severity != Severity.info) d,
    ];
    final errors = all.where((d) => d.severity == Severity.error).length;
    final warnings = all.where((d) => d.severity == Severity.warning).length;

    if (argResults!['format'] == 'json') {
      out.writeln(
        const JsonEncoder.withIndent('  ').convert({
          'version': JsonDiagnosticRenderer.formatVersion,
          'phases': checkedPhases,
          'modules': [
            for (final m in modules)
              {
                'module': m.name,
                'file': m.parsed.file.uri,
                'ok': !all.any(
                  (d) => d.isError && d.span.file.uri == m.parsed.file.uri,
                ),
              },
          ],
          'diagnostics': [for (final d in all) d.toJson()],
          'errors': errors,
          'warnings': warnings,
        }),
      );
    } else {
      const renderer = TextDiagnosticRenderer();
      for (final d in all) {
        out.writeln(renderer.render(d));
      }
      out.writeln(
        '${modules.length} module${modules.length == 1 ? '' : 's'} checked '
        '(phases: ${checkedPhases.join(', ')}): '
        '$errors error${errors == 1 ? '' : 's'}, '
        '$warnings warning${warnings == 1 ? '' : 's'}.',
      );
    }
    return errors == 0;
  }
}

/// `prooflang inspect <file> --format tokens|ast|ir|dependencies|obligations`.
final class InspectCommand extends SourceCommand {
  @override
  final name = 'inspect';

  @override
  final description = 'Print an internal representation of one source file.';

  InspectCommand(super.out, super.err) {
    argParser
      ..addOption(
        'format',
        allowed: ['tokens', 'ast', 'ir', 'dependencies', 'obligations'],
        defaultsTo: 'ast',
        help: 'What to print. ir, dependencies and obligations are JSON.',
      )
      ..addFlag(
        'spans',
        defaultsTo: true,
        help: 'Include source spans (line:col) in token and AST output.',
      );
  }

  @override
  String get invocation =>
      'prooflang inspect <file> [--format tokens|ast|ir|dependencies|obligations]';

  @override
  Future<bool> run() async {
    final rest = argResults!.rest;
    if (rest.length != 1) usageException('Give exactly one source file.');
    final files = collectSources(rest);
    if (files == null) return false;
    final path = files.single;
    final format = argResults!['format'] as String;
    final spans = argResults!['spans'] as bool;

    final List<Diagnostic> diagnostics;
    switch (format) {
      case 'tokens':
        final lexed = lex(SourceFile(path, File(path).readAsStringSync()));
        for (final t in lexed.tokens) {
          out.writeln(spans ? '${t.span.startLocation}\t$t' : '$t');
        }
        diagnostics = lexed.diagnostics;
      case 'ast':
        final result = parse(SourceFile(path, File(path).readAsStringSync()));
        out.write(dumpAst(result.module, includeSpans: spans));
        diagnostics = result.diagnostics;
      default:
        final compilation = compileAll([path]).single;
        diagnostics = compilation.diagnostics
            .where((d) => d.severity != Severity.info)
            .toList();
        final module = compilation.moduleForPath(path);
        if (module != null) {
          final json = switch (format) {
            'ir' => IrJson.module(module),
            'dependencies' => dependenciesJson(module, compilation.environment),
            _ => obligationsJson(module, compilation.environment),
          };
          out.writeln(const JsonEncoder.withIndent('  ').convert(json));
        }
    }
    if (diagnostics.isNotEmpty) {
      err.write(const TextDiagnosticRenderer().renderAll(diagnostics));
    }
    return !diagnostics.any((d) => d.isError);
  }
}
