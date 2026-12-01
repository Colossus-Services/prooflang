// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:path/path.dart' as p;

import '../ast/ast.dart';
import '../diagnostics/diagnostic_renderer.dart';
import '../ir/ir_decl.dart';
import '../semantics/compilation.dart';
import 'cli.dart';
import 'inspect_formats.dart';
import 'lean_commands.dart';

/// The verdicts of a project's last builds, by declaration name: what
/// `obligations` reports as each one's state. Lean's
/// (`.prooflang/verification.json`) first; for a declaration it has none
/// of, the last build without Lean's (`verification-native.json`). Empty
/// when the project was never built (a file that does not read counts as
/// none).
Map<String, Map<String, Object?>> _lastRecords(String root) {
  Map<String, Map<String, Object?>> read(String path) {
    final file = File(path);
    if (!file.existsSync()) return const {};
    try {
      final json = jsonDecode(file.readAsStringSync()) as Map<String, Object?>;
      return {
        for (final r in (json['records'] as List).cast<Map<String, Object?>>())
          r['declaration'] as String: r,
      };
    } on Object {
      return const {};
    }
  }

  return {...read(nativeRecordsPath(root)), ...read(recordsPath(root))};
}

/// The ProofLang name of an obligation's declaration (`Module.theorem`, or
/// `Module.instance.law`), as verification records name it.
String _declarationOf(String module, IrObligation o) => switch (o.origin) {
  TheoremOrigin(:final theorem) => '$module.${theorem.name}',
  InstanceLawOrigin(:final instance, :final law) =>
    '$module.${instance.name}.$law',
};

/// `prooflang obligations [<file-or-directory>…]` (since 0.51.0): the proof
/// obligations of a project as data, for an agent (or a person) to work
/// on — each with its goal and context printed, its source span, its
/// semantic hash (the id `submit` takes) and its last build's verdict.
/// Without `--all`, only those the last build did not verify.
final class ObligationsCommand extends SourceCommand {
  @override
  final name = 'obligations';

  @override
  final description =
      'List the proof obligations not yet verified (by the last build), '
      'with their goals.';

  ObligationsCommand(super.out, super.err) {
    argParser
      ..addOption(
        'format',
        allowed: ['text', 'json'],
        defaultsTo: 'text',
        help: 'Output format: json is one document, for agents.',
      )
      ..addFlag(
        'all',
        defaultsTo: false,
        help: 'Also list the obligations the last build verified.',
      );
  }

  @override
  String get invocation => 'prooflang obligations [<file-or-directory>...]';

  @override
  Future<bool> run() async {
    final paths = argResults!.rest.isEmpty ? ['.'] : argResults!.rest;
    final files = collectSources(paths);
    if (files == null) return false;
    final all = argResults!['all'] as bool;
    final compilations = compileAll(files);
    final errors = [
      for (final c in compilations)
        for (final d in c.diagnostics)
          if (d.isError) d,
    ];
    if (errors.isNotEmpty) {
      err.write(const TextDiagnosticRenderer().renderAll(errors));
      return false;
    }
    final listed = <Map<String, Object?>>[];
    for (final c in compilations) {
      final records = _lastRecords(c.graph.root);
      for (final m in c.elaboration.modules) {
        final file = c.graph.modules.firstWhere((l) => l.name == m.name).path;
        final json = obligationsJson(m, c.environment);
        final entries = (json['obligations'] as List)
            .cast<Map<String, Object?>>();
        for (var i = 0; i < m.obligations.length; i++) {
          final declaration = _declarationOf(m.name, m.obligations[i]);
          final r = records[declaration];
          // The last build's verdict, when it was about this goal (the
          // record's obligation id is the goal's hash): else none yet.
          final last = r != null && r['obligation'] == m.obligations[i].id
              ? {
                  'status': r['status'],
                  if (r['reason'] != null) 'reason': r['reason'],
                  if (r['checker'] != null) 'checker': r['checker'],
                }
              : {'status': 'unbuilt'};
          if (!all && last['status'] == 'verified') continue;
          listed.add({
            'declaration': declaration,
            'module': m.name,
            'file': file,
            ...entries[i],
            'lastBuild': last,
          });
        }
      }
    }
    if (argResults!['format'] == 'json') {
      out.writeln(
        const JsonEncoder.withIndent('  ')
            .convert({'version': 1, 'obligations': listed}),
      );
    } else {
      for (final o in listed) {
        final last = o['lastBuild'] as Map<String, Object?>;
        final start = (o['span'] as Map<String, Object?>?)?['start'] as Map?;
        final at = start == null ? '' : ' (${o['file']}:${start['line']})';
        out.writeln('${last['status']}  ${o['declaration']}$at');
        out.writeln('  id: ${o['id']}');
        final context = [
          for (final e in (o['context'] as List).cast<Map<String, Object?>>())
            '${e['name']}: ${e['type']}',
        ];
        final goal = (o['goal'] as Map<String, Object?>)['pretty'];
        out.writeln(
          context.isEmpty ? '  ⊢ $goal' : '  ${context.join(', ')} ⊢ $goal',
        );
        if (last['reason'] != null) out.writeln('  why: ${last['reason']}');
      }
      out.writeln(
        '${listed.length} obligation${listed.length == 1 ? '' : 's'}'
        '${all ? '' : ' not verified by the last build'}.',
      );
    }
    return true;
  }
}

/// `prooflang submit OBLIGATION (--by TACTICS | --strategy STRATEGY)
/// [FILE-OR-DIRECTORY…]` (since 0.51.0): checks one candidate proof of one
/// theorem's obligation, without touching the project. The theorem is named
/// by its obligation id (from `obligations`) or as `Module.theorem`.
///
/// The candidate replaces the theorem's `proof` block (or is added after
/// the theorem, when it has none) in a copy of the project's sources, which
/// is built — with Lean, or with `--native` without it — exactly as `build`
/// would; the candidate's obligation then has a verdict like any other.
/// Nothing is trusted: a candidate counts only when the kernel accepted it.
/// With `--apply`, a verified candidate is written into the source file.
final class SubmitCommand extends SourceCommand {
  @override
  final name = 'submit';

  @override
  final description =
      'Check a candidate proof of one obligation; with --apply, write it '
      'into the source once it is verified.';

  SubmitCommand(super.out, super.err) {
    argParser
      ..addOption(
        'by',
        help:
            'The candidate as Lean tactics (a `by:` block; `\\n` separates '
            'lines).',
      )
      ..addOption(
        'strategy',
        help:
            'The candidate as a ProofLang strategy (`automatic`, '
            '`search(depth = 2, timeout = 10s)`, …).',
      )
      ..addFlag(
        'native',
        defaultsTo: false,
        help: 'Check it without Lean (`build --native`).',
      )
      ..addFlag(
        'apply',
        defaultsTo: false,
        help: 'Write the candidate into the source file once it is verified.',
      )
      ..addOption(
        'format',
        allowed: ['text', 'json'],
        defaultsTo: 'text',
        help: 'Output format: json is one document, for agents.',
      );
  }

  @override
  String get invocation =>
      'prooflang submit <obligation-id|Module.theorem> '
      '(--by <tactics> | --strategy <strategy>) [<file-or-directory>...]';

  @override
  Future<bool> run() async {
    final rest = argResults!.rest;
    if (rest.isEmpty) usageException('Name the obligation to prove.');
    final target = rest.first;
    final by = argResults!['by'] as String?;
    final strategy = argResults!['strategy'] as String?;
    if ((by == null) == (strategy == null)) {
      usageException('Give the candidate as exactly one of --by, --strategy.');
    }
    // Natively a `by:` block the tactics cannot run goes to the prover, as
    // in `build --native`: the statement is then proved, not necessarily
    // by the candidate, which Lean may reject. Never written into the
    // source on that ground.
    final native = argResults!['native'] as bool;
    if (by != null && native && argResults!['apply'] as bool) {
      usageException(
        '--apply with --native takes a --strategy only: natively a `by:` '
        'block may be completed by the prover, and Lean may reject it. '
        'Check it with Lean (no --native) to apply it.',
      );
    }
    final files = collectSources(rest.length > 1 ? rest.sublist(1) : ['.']);
    if (files == null) return false;
    final compilations = compileAll(files);

    // The obligation: a theorem's, by id or by name.
    final found = _find(compilations, target);
    if (found == null) {
      err.writeln(
        'prooflang: no theorem obligation $target (give an id from '
        '`prooflang obligations`, or Module.theorem)',
      );
      return false;
    }
    final (compilation, module, obligation, theorem) = found;
    final loaded = compilation.graph.modules.firstWhere(
      (l) => l.name == module,
    );
    final source = loaded.parsed.file.text;
    final proof = _proofText(theorem, by: by, strategy: strategy);
    final edited = _replaceProof(
      loaded.parsed.module.declarations,
      source,
      theorem,
      proof,
    );
    if (edited == null) {
      err.writeln('prooflang: no theorem $theorem in ${loaded.path}');
      return false;
    }

    // A copy of the project's sources with the candidate in, built there.
    final root = compilation.graph.root;
    final tmp = Directory.systemTemp.createTempSync('prooflang_submit_');
    try {
      _copySources(root, tmp.path);
      final copied = p.join(tmp.path, p.relative(loaded.path, from: root));
      File(copied).writeAsStringSync(edited);
      final buildOut = StringBuffer(), buildErr = StringBuffer();
      await runCli(
        ['build', tmp.path, if (native) '--native', '--format', 'json'],
        out: buildOut,
        err: buildErr,
      );
      final declaration = '$module.$theorem';
      final text = buildOut.toString();
      Map<String, Object?>? record;
      final start = text.lastIndexOf('{\n  "version"');
      if (start >= 0) {
        try {
          final json = jsonDecode(text.substring(start)) as Map;
          for (final r
              in (json['records'] as List).cast<Map<String, Object?>>()) {
            if (r['declaration'] == declaration) record = r;
          }
        } on FormatException {
          record = null;
        }
      }
      final verified = record?['status'] == 'verified';
      final apply = argResults!['apply'] as bool;
      if (verified && apply) File(loaded.path).writeAsStringSync(edited);
      final reason = record == null
          ? 'the build did not check it:\n${buildErr.toString().trim()}'
          : record['reason'] as String?;
      if (argResults!['format'] == 'json') {
        out.writeln(
          const JsonEncoder.withIndent('  ').convert({
            'version': 1,
            'declaration': declaration,
            'obligation': obligation.id,
            'status': record?['status'] ?? 'failed',
            if (reason != null && !verified) 'reason': reason,
            'applied': verified && apply,
            'proof': proof,
          }),
        );
      } else if (verified) {
        out.writeln(
          '✓ verified  $declaration'
          '${apply ? ' — written into ${loaded.path}' : ' (not applied: '
                    'add --apply to write it into ${loaded.path})'}',
        );
        if (by != null && native) {
          out.writeln(
            '  note: natively, a `by:` block the tactics do not run is '
            'proved by the prover instead; check it with Lean to rely on '
            'the tactics themselves.',
          );
        }
      } else {
        out.writeln('✗ not verified  $declaration — ${reason ?? 'failed'}');
      }
      return verified;
    } finally {
      tmp.deleteSync(recursive: true);
    }
  }

  /// The theorem obligation [target] names (its id, or `Module.theorem`)
  /// among [compilations]: the compilation, module, obligation and theorem
  /// name. Null when none (or only an instance law's) matches.
  static (Compilation, String, IrObligation, String)? _find(
    List<Compilation> compilations,
    String target,
  ) {
    for (final c in compilations) {
      for (final m in c.elaboration.modules) {
        for (final o in m.obligations) {
          if (o.origin case TheoremOrigin(:final theorem)
              when o.id == target || '${m.name}.${theorem.name}' == target) {
            return (c, m.name, o, theorem.name);
          }
        }
      }
    }
    return null;
  }

  /// The `proof` block for [theorem]: `by:` with the tactics [by] (`\n`,
  /// literal or escaped, separating lines), or `strategy` [strategy].
  static String _proofText(String theorem, {String? by, String? strategy}) {
    if (strategy != null) return 'proof $theorem: strategy ${strategy.trim()}';
    final lines = by!.replaceAll(r'\n', '\n').split('\n');
    return [
      'proof $theorem:',
      '    by:',
      for (final l in lines) '        ${l.trimRight()}',
    ].join('\n');
  }

  /// [source] with [theorem]'s `proof` block replaced by [proof], or with
  /// [proof] after the theorem when it has none; null when the module
  /// declares no such theorem. [declarations] are the module's, parsed
  /// from [source].
  static String? _replaceProof(
    List<Declaration> declarations,
    String source,
    String theorem,
    String proof,
  ) {
    for (final d in declarations) {
      if (d is ProofDecl && d.name.name == theorem) {
        return source.replaceRange(d.span.start, d.span.end, proof);
      }
    }
    for (final d in declarations) {
      if (d is TheoremDecl && d.name.name == theorem) {
        final end = d.span.end;
        // After the theorem's last line, a blank line before: what follows
        // keeps its own separation.
        return '${source.substring(0, end)}\n\n$proof${source.substring(end)}';
      }
    }
    return null;
  }

  /// Copies the project at [root] into [into]: its sources and
  /// configuration, not what builds generate (`generated/`, `.prooflang/`),
  /// which the copy's build makes afresh.
  static void _copySources(String root, String into) {
    for (final e in Directory(root).listSync(recursive: true)) {
      final relative = p.relative(e.path, from: root);
      final top = p.split(relative).first;
      if (top == 'generated' || top == '.prooflang') continue;
      if (e is File &&
          (e.path.endsWith('.prooflang') ||
              p.basename(e.path) == 'prooflang.toml')) {
        final to = File(p.join(into, relative));
        to.parent.createSync(recursive: true);
        e.copySync(to.path);
      }
    }
  }
}
