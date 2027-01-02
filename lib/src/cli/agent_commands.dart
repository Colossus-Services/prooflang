// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:path/path.dart' as p;

import '../ast/ast.dart';
import '../diagnostics/diagnostic.dart';
import '../diagnostics/diagnostic_renderer.dart';
import '../importer/ir_to_prooflang.dart';
import '../importer/lean_exporter_runner.dart';
import '../importer/lean_to_ir.dart';
import '../ir/ir_decl.dart';
import '../ir/ir_match.dart';
import '../ir/ir_printer.dart';
import '../ir/ir_term.dart';
import '../lean/lean_project.dart';
import '../semantics/compilation.dart';
import '../semantics/elaborator.dart';
import 'cli.dart';
import 'import_command.dart';
import 'inspect_formats.dart';
import 'lean_commands.dart';

/// One records file of a project's last builds: its records by declaration
/// name, and when it was written (what a source edited since makes stale).
typedef _Records = ({Map<String, Map<String, Object?>> byName, DateTime at});

/// The records files of [root]'s last builds: Lean's
/// (`.prooflang/verification.json`), then the last build without Lean's
/// (`verification-native.json`); a missing file (or one that does not read)
/// is left out. For [ObligationsCommand.run], which takes each
/// obligation's verdict from them ([_lastVerdict]).
List<_Records> _lastRecords(String root) => [
  for (final path in [recordsPath(root), nativeRecordsPath(root)])
    ?_readRecords(path),
];

/// The records file at [path], or null. For [_lastRecords].
_Records? _readRecords(String path) {
  final file = File(path);
  if (!file.existsSync()) return null;
  try {
    final json = jsonDecode(file.readAsStringSync()) as Map<String, Object?>;
    return (
      byName: {
        for (final r in (json['records'] as List).cast<Map<String, Object?>>())
          r['declaration'] as String: r,
      },
      at: file.lastModifiedSync(),
    );
  } on Object {
    return null;
  }
}

/// The verdict `obligations` reports for [declaration], whose goal hashes
/// to [id], in a source last edited at [edited]: the newest record of
/// [files] for this goal (a record of another statement is no verdict on
/// this one; between Lean's and the native build's, the newer file). A
/// record older than the source is `edited`: the goal's id hashes the goal
/// alone, so it would still match after the proof changed (or went).
/// `unbuilt` when there is none.
Map<String, Object?> _lastVerdict(
  List<_Records> files,
  String declaration,
  String id,
  DateTime edited,
) {
  _Records? newest;
  for (final f in files) {
    final r = f.byName[declaration];
    if (r == null || r['obligation'] != id) continue;
    if (newest == null || f.at.isAfter(newest.at)) newest = f;
  }
  if (newest == null) return {'status': 'unbuilt'};
  final r = newest.byName[declaration]!;
  if (edited.isAfter(newest.at)) {
    return {'status': 'edited', 'previous': r['status']};
  }
  return {
    'status': r['status'],
    if (r['reason'] != null) 'reason': r['reason'],
    if (r['checker'] != null) 'checker': r['checker'],
  };
}

/// The ProofLang name of an obligation's declaration (`Module.theorem`, or
/// `Module.instance.law`), as verification records name it: the key
/// [ObligationsCommand.run] looks its verdict up by, and the name
/// [SubmitCommand] reports.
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
        final edited = File(file).lastModifiedSync();
        final json = obligationsJson(m, c.environment);
        final entries = (json['obligations'] as List)
            .cast<Map<String, Object?>>();
        for (var i = 0; i < m.obligations.length; i++) {
          final declaration = _declarationOf(m.name, m.obligations[i]);
          final last = _lastVerdict(
            records,
            declaration,
            m.obligations[i].id,
            edited,
          );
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
        if (last['previous'] != null) {
          out.writeln(
            '  edited since the last build (which said ${last['previous']})',
          );
        }
      }
      out.writeln(
        '${listed.length} obligation${listed.length == 1 ? '' : 's'}'
        '${all ? '' : ' not verified by the last build'}.',
      );
    }
    return true;
  }
}

/// `prooflang find PATTERN [FILE-OR-DIRECTORY…]` (since 0.58.0): the
/// theorems whose statement (its goal, or one of its hypotheses) contains
/// [PATTERN], a ProofLang proposition or term in which each `_` is a hole
/// (`_ ∣ _ * _`): with the matching theorem's statement, obligation id and
/// last build's verdict, and how to cite it. With `--lean MODULE`, the
/// theorems of that Lean module instead, imported as `import-lean --all`
/// would (only what it can express is searched).
///
/// The pattern is elaborated in the scope of the searched modules, so its
/// names are theirs, and matched against the elaborated IR: `a * b` in a
/// group and `n * m` in ℕ both match `_ * _`, and a bound variable's name
/// does not matter.
final class FindCommand extends SourceCommand {
  @override
  final name = 'find';

  @override
  final description =
      'List the theorems whose statement contains a pattern (`_` is a '
      'hole), in the project or a Lean module.';

  FindCommand(super.out, super.err) {
    argParser
      ..addOption(
        'lean',
        help:
            'Search this Lean module (`Mathlib.Order.Basic`) instead of the '
            'project: what `import-lean --all` imports of it.',
      )
      ..addOption(
        'format',
        allowed: ['text', 'json'],
        defaultsTo: 'text',
        help: 'Output format: json is one document, for agents.',
      )
      ..addOption(
        'lean-packages',
        help:
            'With --lean: a .lake/packages directory holding a built Mathlib.',
      );
  }

  @override
  String get invocation =>
      'prooflang find <pattern> [<file-or-directory>...] [--lean <Module>]';

  @override
  Future<bool> run() async {
    final rest = argResults!.rest;
    if (rest.isEmpty) usageException('Give the pattern to find.');
    final pattern = rest.first;
    final lean = argResults!['lean'] as String?;
    if (lean != null && rest.length > 1) {
      usageException('--lean searches a Lean module: give no project paths.');
    }

    final List<Compilation> compilations;
    // For a Lean module: each imported theorem's Lean name.
    Map<ConstRef, String> leanNames = const {};
    if (lean != null) {
      final imported = await _importLean(lean);
      if (imported == null) return false;
      compilations = [imported.compilation];
      leanNames = {
        for (final MapEntry(:key, :value) in imported.imported.origins.entries)
          key: value,
      };
    } else {
      final files = collectSources(rest.length > 1 ? rest.sublist(1) : ['.']);
      if (files == null) return false;
      compilations = compileAll(files);
      final errors = [
        for (final c in compilations)
          for (final d in c.diagnostics)
            if (d.isError) d,
      ];
      if (errors.isNotEmpty) {
        err.write(const TextDiagnosticRenderer().renderAll(errors));
        return false;
      }
    }

    final found = <Map<String, Object?>>[];
    String? patternText;
    // Why the pattern did not elaborate in the first project it failed in:
    // reported when it elaborates in none. A project whose scope lacks a
    // name the pattern uses (`double`, declared by another) is skipped.
    List<Diagnostic>? firstFailure;
    var searched = 0;
    for (final c in compilations) {
      final env = c.environment;
      final elaborated = elaboratePattern(env, [
        for (final m in c.elaboration.modules) m.name,
      ], pattern);
      final statement = elaborated.statement;
      if (statement == null) {
        firstFailure ??= elaborated.diagnostics;
        continue;
      }
      searched++;
      final printer = IrPrinter(implicitArity: env.implicitArity);
      patternText ??= printer.term(statement);
      final records = lean == null
          ? _lastRecords(c.graph.root)
          : const <_Records>[];
      for (final m in c.elaboration.modules) {
        if (m.name == patternModuleName) continue;
        final file = c.graph.modules.firstWhere((l) => l.name == m.name).path;
        final edited = lean == null ? File(file).lastModifiedSync() : null;
        for (final o in m.obligations) {
          if (o.origin is! TheoremOrigin) continue;
          final theorem = (o.origin as TheoremOrigin).theorem;
          final where = _whereMatches(statement, o);
          if (where == null) continue;
          final declaration = _declarationOf(m.name, o);
          final leanName = leanNames[theorem];
          found.add({
            'declaration': declaration,
            'module': m.name,
            if (lean == null) 'file': file,
            if (lean == null && o.span != null)
              'line': o.span!.startLocation.line,
            'id': o.id,
            'statement': printer.sequent(o.context, o.goal),
            'matched': where,
            'lean': ?leanName,
            if (edited != null)
              'lastBuild': _lastVerdict(records, declaration, o.id, edited),
            // How a proof cites it: a strategy's lemma list for a project
            // theorem (qualified: a bare name two imported modules declare
            // is ambiguous), a `by:` block's tactic for a Lean one.
            'cite': lean != null
                ? {'by': 'exact ${leanName ?? theorem.name}'}
                : {'strategy': 'simplify(using = [${theorem.qualified}])'},
          });
        }
      }
    }
    if (searched == 0 && firstFailure != null) {
      err.write(const TextDiagnosticRenderer().renderAll(firstFailure));
      err.writeln('prooflang: the pattern does not elaborate');
      return false;
    }

    if (argResults!['format'] == 'json') {
      out.writeln(
        const JsonEncoder.withIndent('  ').convert({
          'version': 1,
          'pattern': patternText,
          'lean': ?lean,
          'matches': found,
        }),
      );
      return true;
    }
    for (final f in found) {
      // A Lean module's theorems have no build of ours.
      final status = lean != null
          ? 'lean'
          : (f['lastBuild'] as Map<String, Object?>)['status'];
      final at = f['file'] == null
          ? ''
          : ' (${f['file']}${f['line'] == null ? '' : ':${f['line']}'})';
      out.writeln('$status  ${f['declaration']}$at');
      if (f['lean'] != null) out.writeln('  lean: ${f['lean']}');
      out.writeln('  id: ${f['id']}');
      out.writeln('  ${f['statement']}');
      final where = f['matched'] as Map<String, Object?>;
      if (where['in'] != 'goal') {
        out.writeln('  matched in ${where['in']} ${where['name']}');
      }
      final cite = f['cite'] as Map<String, Object?>;
      out.writeln(
        cite['by'] != null
            ? '  cite: by: ${cite['by']} …'
            : '  cite: strategy ${cite['strategy']}',
      );
    }
    out.writeln(
      '${found.length} theorem${found.length == 1 ? '' : 's'} '
      'match${found.length == 1 ? 'es' : ''} $patternText.',
    );
    return true;
  }

  /// Where [pattern] occurs in [o]'s sequent: `{in: goal}`, else the first
  /// context entry whose type contains it, by its kind (`{in: hypothesis,
  /// name: h}`, `{in: variable, name: s}` for a variable's type, `{in:
  /// instance, …}`); null when nowhere. For [run].
  static Map<String, Object?>? _whereMatches(IrTerm pattern, IrObligation o) {
    if (irOccurs(pattern, o.goal)) return {'in': 'goal'};
    for (final e in o.context) {
      if (irOccurs(pattern, e.binder.type)) {
        return {'in': e.kind.name, 'name': e.binder.name};
      }
    }
    return null;
  }

  /// The Lean module [lean], imported and self-checked as `import-lean
  /// --all` imports it; null, with the reason on [err], when it cannot be.
  /// For `--lean`.
  Future<ImportOutcome?> _importLean(String lean) async {
    try {
      final workspace = hostMathlibLocator()
          .locate(flag: argResults!['lean-packages'] as String?)
          .workspace;
      final export = await runLeanExporter(
        workspace: workspace,
        module: lean,
        declarations: const ['--all'],
        values: true,
        launcher: leanLauncherFor(this),
        compiled: hostCompiledScripts(),
      );
      final outcome = checkedImport(
        LeanToIr(export, module: 'Imported').convert(),
        bulk: true,
        reconvert: (opaque) => LeanToIr(
          export,
          module: 'Imported',
          opaqueDefinitions: opaque,
        ).convert(),
      );
      if (!outcome.ok) {
        err.writeln('prooflang: nothing of $lean could be imported to search');
        return null;
      }
      return outcome;
    } on LeanSetupError catch (e) {
      err.writeln('prooflang: $e');
    } on LeanExportError catch (e) {
      err.writeln('prooflang: $e');
    } on UnprintableIrError catch (e) {
      err.writeln('prooflang: cannot import $lean: ${e.message}');
    }
    return null;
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
      )
      ..addOption(
        'lean-packages',
        help:
            'A built Mathlib\'s .lake/packages, as for `build` (default: '
            'the project\'s `[lean] packages`, else one found).',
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

    // The obligation: a theorem's, by id or by name. An id is the goal's
    // hash, so two theorems with one statement share it: then the name
    // must say which.
    final matches = _find(compilations, target);
    if (matches.isEmpty) {
      err.writeln(
        'prooflang: no theorem obligation $target (give an id from '
        '`prooflang obligations`, or Module.theorem)',
      );
      return false;
    }
    if (matches.length > 1) {
      err.writeln(
        'prooflang: $target is the goal of several theorems; name one: '
        '${[for (final (_, m, _, t) in matches) '$m.$t'].join(', ')}',
      );
      return false;
    }
    final (compilation, module, obligation, theorem) = matches.single;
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

    // With Lean, the project's Mathlib, found from the project itself: the
    // copy lives elsewhere, where a relative `[lean] packages` would not
    // resolve.
    final root = compilation.graph.root;
    String? packages;
    if (!native) {
      try {
        packages = hostMathlibLocator()
            .locate(
              flag: argResults!['lean-packages'] as String?,
              configured: compilation.graph.config?.leanPackages,
              projectRoot: root,
            )
            .packagesDir;
      } on LeanSetupError catch (e) {
        err.writeln('prooflang: $e');
        return false;
      }
    }

    // A copy of the project's modules with the candidate in, built there.
    final tmp = Directory.systemTemp.createTempSync('prooflang_submit_');
    try {
      _copyProject(compilation, tmp.path);
      final copied = p.join(tmp.path, p.relative(loaded.path, from: root));
      File(copied).writeAsStringSync(edited);
      final buildOut = StringBuffer(), buildErr = StringBuffer();
      await runCli(
        [
          'build',
          tmp.path,
          if (native) '--native',
          if (packages != null) ...['--lean-packages', p.absolute(packages)],
          '--format',
          'json',
        ],
        out: buildOut,
        err: buildErr,
      );
      final declaration = '$module.$theorem';
      final text = buildOut.toString();
      Map<String, Object?>? record;
      // The build's JSON document is the last thing on its stdout: a Lean
      // build writes `Mathlib: …` (and `Certificate: …`) lines before it,
      // and front-end diagnostics stop it before any.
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
      // No record: the build stopped first (the candidate does not parse,
      // say), its diagnostics on stdout before any JSON.
      final reason = record == null
          ? 'the build did not check it:\n'
                    '${(start >= 0 ? text.substring(0, start) : text).trim()}\n'
                    '${buildErr.toString().trim()}'
                .trim()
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
            // Natively a `by:` block the tactics do not run is proved by
            // the prover instead: the tactics themselves are unchecked.
            'tacticsChecked': by == null || !native,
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

  /// The theorem obligations [target] names (its id, or `Module.theorem`)
  /// among [compilations]: each with its compilation, module and theorem
  /// name. Empty when none (or only an instance law's) matches; more than
  /// one for an id several theorems' goals share.
  static List<(Compilation, String, IrObligation, String)> _find(
    List<Compilation> compilations,
    String target,
  ) => [
    for (final c in compilations)
      for (final m in c.elaboration.modules)
        for (final o in m.obligations)
          if (o.origin case TheoremOrigin(:final theorem)
              when o.id == target || '${m.name}.${theorem.name}' == target)
            (c, m.name, o, theorem.name),
  ];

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

  /// Copies [c]'s project into [into]: the modules it compiled (not every
  /// `.prooflang` under its root: an unrelated broken file would stop the
  /// copy's build), its `prooflang.toml`, and what its earlier builds
  /// generated (`generated/`: the Lean build and the native cache, so the
  /// copy's build reuses them; not the shared `.lake/packages`, nor links).
  /// The records (`.prooflang/`) stay out: the copy's are its own.
  static void _copyProject(Compilation c, String into) {
    final root = c.graph.root;
    void copy(File f) {
      final to = File(p.join(into, p.relative(f.path, from: root)));
      to.parent.createSync(recursive: true);
      f.copySync(to.path);
    }

    for (final m in c.graph.modules) {
      copy(File(m.path));
    }
    final toml = File(p.join(root, 'prooflang.toml'));
    if (toml.existsSync()) copy(toml);
    final generated = Directory(p.join(root, 'generated'));
    if (!generated.existsSync()) return;
    for (final e in generated.listSync(recursive: true, followLinks: false)) {
      if (e is! File) continue;
      if (p.split(p.relative(e.path, from: root)).contains('packages')) {
        continue;
      }
      copy(e);
    }
  }
}
