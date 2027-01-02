// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:args/command_runner.dart';
import 'package:path/path.dart' as p;

import '../diagnostics/diagnostic.dart';
import '../diagnostics/diagnostic_renderer.dart';
import '../ir/ir_decl.dart';
import '../ir/ir_printer.dart';
import '../lean/certificate_export.dart';
import '../lean/lean_build.dart';
import '../lean/lean_codegen.dart';
import '../lean/lean_names.dart';
import '../lean/lean_project.dart';
import '../lean/mathlib_locator.dart';
import '../lean/verification.dart';
import '../process/compiled_scripts.dart';
import '../process/lean_launcher.dart';
import '../proof/proof_planner.dart';
import '../semantics/compilation.dart';
import '../source/source_file.dart';
import '../native/native_build.dart';
import '../verify/offline_verify.dart';
import 'cli.dart';

export '../lean/mathlib_locator.dart' show leanPackagesEnv;

/// The locator for this machine: the real platform, environment and home.
MathlibLocator hostMathlibLocator() => MathlibLocator(
  platform: Platform.isMacOS
      ? HostPlatform.macos
      : Platform.isLinux
      ? HostPlatform.linux
      : Platform.isWindows
      ? HostPlatform.windows
      : HostPlatform.other,
  environment: Platform.environment,
  home: Platform.environment['HOME'] ?? Platform.environment['USERPROFILE'],
  exists: (path) => Directory(path).existsSync(),
);

/// Where this machine keeps ProofLang's Lean programs compiled (since 0.161.0),
/// or null where it has no folder for caches.
CompiledScripts? hostCompiledScripts() =>
    switch (hostMathlibLocator().compiledScriptsFolder) {
      final folder? => CompiledScripts(folder),
      null => null,
    };

/// How [command] starts Lean: at a lower priority with the command line's
/// `--nice` (since 0.150.0).
LeanLauncher leanLauncherFor(Command<bool> command) =>
    LeanLauncher(nice: command.globalResults?.flag('nice') ?? false);

/// Where a project's generated Lake project and verification records live.
String leanOutputDir(String root) => p.join(root, 'generated', 'lean');

String recordsPath(String root) =>
    p.join(root, '.prooflang', 'verification.json');

/// Where the records of the last build or verification *without* Lean
/// (`build --native`, `verify --offline`) live (since 0.51.0), apart from
/// Lean's ([recordsPath]), which they must not replace.
String nativeRecordsPath(String root) =>
    p.join(root, '.prooflang', 'verification-native.json');

/// Commands that run the pipeline into Lean.
abstract base class _LeanCommand extends SourceCommand {
  _LeanCommand(super.out, super.err) {
    argParser.addOption(
      'lean-packages',
      help:
          'A .lake/packages directory holding a built Mathlib '
          '(default: \$$leanPackagesEnv, then prooflang.toml [lean] packages, '
          'then the cache folders <cache>/prooflang/$mathlibCacheFolderName).',
    );
  }

  /// The Mathlib to use for [c]; throws [LeanSetupError] if none is found.
  /// Notes about skipped stale copies are printed, so they are never
  /// silently ignored.
  MathlibLocation locateMathlib(Compilation c) {
    final location = hostMathlibLocator().locate(
      flag: argResults!['lean-packages'] as String?,
      configured: c.graph.config?.leanPackages,
      projectRoot: c.graph.root,
    );
    for (final s in location.skipped) {
      out.writeln('note: skipped Mathlib $s');
    }
    return location;
  }

  /// Compiles [paths] through the front end; reports and returns null if
  /// anything fails, since Lean must never see input an earlier phase
  /// rejected.
  List<Compilation>? frontEnd(List<String> paths, {bool showInfo = false}) {
    final files = collectSources(paths);
    if (files == null) return null;
    final compilations = compileAll(files);
    final problems = [
      for (final c in compilations)
        for (final d in c.diagnostics)
          if (d.severity != Severity.info || showInfo) d,
    ];
    printDiagnostics(problems);
    if (compilations.any((c) => c.hasErrors)) {
      out.writeln('Stopped before Lean: fix the errors above first.');
      return null;
    }
    return compilations;
  }

  void printDiagnostics(Iterable<Diagnostic> diagnostics) {
    const renderer = TextDiagnosticRenderer();
    for (final d in diagnostics) {
      out.writeln(renderer.render(d));
    }
  }

  Map<String, SourceFile> sourcesOf(Compilation c) => {
    for (final m in c.graph.modules) m.name: m.parsed.file,
  };

  /// Runs the Lean stage. [mathlib] is required when [run] is true (Lean
  /// needs it); `export-lean` may pass null and get a plain lakefile.
  Future<LeanBuildResult> lean(
    Compilation c, {
    required bool run,
    MathlibLocation? mathlib,
    bool certify = false,
    String? searchScriptsFrom,
    bool explain = false,
    bool incremental = false,
  }) => buildLean(
    modules: c.elaboration.modules,
    sources: sourcesOf(c),
    typeOf: (r) => c.environment[r]?.type,
    structureOf: c.environment.structure,
    externOf: c.environment.extern,
    unfoldingOf: c.environment.anyUnfolding,
    options: LeanBuildOptions(
      outputDir: leanOutputDir(c.graph.root),
      sharedPackages: mathlib?.packagesDir,
      runLean: run,
      extraImports: c.graph.config?.leanImports ?? const [],
      parallelism: Platform.numberOfProcessors > 2
          ? Platform.numberOfProcessors ~/ 2
          : 1,
      certify: certify,
      searchScriptsFrom: searchScriptsFrom,
      explain: explain,
      incremental: incremental,
      launcher: leanLauncherFor(this),
      compiledScripts: hostCompiledScripts(),
    ),
  );
}

/// `prooflang build` (and `prooflang verify`): every phase, through Lean
/// compilation and the kernel axiom audit.
final class BuildCommand extends _LeanCommand {
  /// `verify` also fails unless *every* obligation is verified; `build`
  /// fails only on errors (an open obligation is not an error).
  final bool strict;

  @override
  String get name => strict ? 'verify' : 'build';

  @override
  String get description => strict
      ? 'Build and fail unless every proof obligation is kernel-verified.'
      : 'Check, generate Lean, compile it and audit every proof.';

  BuildCommand(super.out, super.err, {required this.strict}) {
    argParser
      ..addOption(
        'format',
        allowed: ['text', 'json'],
        defaultsTo: 'text',
        help: 'Output format for the verification report.',
      )
      ..addFlag(
        'info',
        defaultsTo: false,
        help: 'Also print informational diagnostics.',
      )
      ..addFlag(
        'certify',
        defaultsTo: false,
        help:
            'Also export a proof certificate of the verified obligations '
            '(generated/certificate/), for `verify --offline`.',
      )
      ..addFlag(
        'native',
        defaultsTo: false,
        help:
            'Build without Lean: prove what ProofLang can prove itself, '
            'write a certificate of it (generated/certificate-native/, '
            'apart from the one `--certify` makes), and check it with '
            'ProofLang\'s kernel. The rest is reported as needing Lean.',
      )
      ..addFlag(
        'explain',
        defaultsTo: false,
        help:
            'Say why a proof failed in more detail: natively, what was '
            'tried at the failing claim (the prover\'s strategies, the '
            'lemmas `search` applied, the rewrites); with Lean, the '
            'alternatives `strategy automatic` tried there. Natively, also '
            'the slowest obligations.',
      )
      ..addFlag(
        'incremental',
        defaultsTo: false,
        help:
            'With Lean: do not prove again a theorem an earlier '
            '--incremental build verified, when neither it nor anything it '
            'depends on changed since; reuse its record instead (marked '
            '"earlier build"). Ignored with --certify.',
      )
      ..addFlag(
        'cache',
        defaultsTo: true,
        help:
            'With --native: reuse the previous native build\'s proofs '
            '(generated/native-cache/), each checked by the kernel again, '
            'and its verdicts on what needs Lean.',
      );
    if (strict) {
      argParser
        ..addFlag(
          'offline',
          defaultsTo: false,
          help:
              'Verify without Lean: check the certificate of the last '
              '`build --certify` with ProofLang\'s own kernel.',
        )
        ..addFlag(
          'trust-elaboration',
          defaultsTo: false,
          help:
              'With --offline: also accept obligations whose statement could '
              'not be fully linked to ProofLang (recorded as `link: source`: '
              'they hold if Lean elaborated the generated source).',
        );
    }
  }

  @override
  String get invocation => 'prooflang $name [<file-or-directory>...]';

  @override
  Future<bool> run() async {
    final paths = argResults!.rest.isEmpty ? ['.'] : argResults!.rest;
    final showInfo = argResults!['info'] as bool;
    final compilations = frontEnd(paths, showInfo: showInfo);
    if (compilations == null) return false;

    final records = <VerificationRecord>[];
    var hasErrors = false;
    var compiled = 0, reused = 0, modules = 0;
    final native = argResults!['native'] as bool;
    // A native build ends by checking its certificate, exactly offline.
    final offline = native || (strict && argResults!['offline'] as bool);
    final certify = argResults!['certify'] as bool;
    if (offline && certify) {
      usageException(
        '--certify makes a certificate with Lean; --offline and --native '
        'do not use Lean',
      );
    }
    for (final c in compilations) {
      // The native certificate lives apart from the Lean-made one, which a
      // native build must never replace.
      final dir = native
          ? nativeCertificateDir(leanOutputDir(c.graph.root))
          : certificateDir(leanOutputDir(c.graph.root));
      LeanBuildResult? nativeGenerated;
      if (native) {
        final generated = nativeGenerated = await lean(c, run: false);
        final watch = Stopwatch()..start();
        final NativeBuildResult n;
        try {
          n = buildNative(
            modules: c.elaboration.modules,
            outputs: [
              for (final o in generated.outputs)
                if (o.proofLangModule.isNotEmpty) o,
            ],
            certificateDir: dir,
            scriptsUsed: generated.scriptsUsed,
            explain: argResults!['explain'] as bool,
            // Beside the certificate, never in it (since 0.47.0).
            cacheDirectory: argResults!['cache'] as bool
                ? p.join(p.dirname(dir), 'native-cache')
                : null,
          );
        } on NativeSnapshotError catch (e) {
          err.writeln('prooflang: $e');
          return false;
        }
        final sink = argResults!['format'] == 'json' ? err : out;
        // Stdout stays one JSON document in JSON mode.
        final cached = n.cacheHits > 0 ? ', ${n.cacheHits} from the cache' : '';
        sink.writeln(
          'Native: ${n.proved.length} proved without Lean, '
          '${n.unproved.length} need Lean$cached '
          '(${watch.elapsedMilliseconds} ms); certificate in $dir',
        );
        // `--explain`: what was tried at each failing step (since 0.37.0).
        for (final MapEntry(key: name, value: lines)
            in n.explanations.entries) {
          sink
            ..writeln('explain $name — ${n.unproved[name]}')
            ..writeln(lines.join('\n'));
        }
        // And the slowest obligations (since 0.47.0): where the time went.
        if (argResults!['explain'] as bool) {
          final slowest = n.timings.entries.toList()
            ..sort((a, b) => b.value.compareTo(a.value));
          for (final MapEntry(key: name, value: ms) in slowest.take(5)) {
            final verdict = n.unproved.containsKey(name)
                ? 'needs Lean'
                : 'proved';
            sink.writeln('time $name — $ms ms ($verdict)');
          }
        }
      }
      if (offline) {
        // No Lean: regenerate the Lean the certified build compiled (with
        // the search scripts it replayed, shipped in the certificate), to
        // match the manifest; then check the certificate. A native build
        // has just generated it, with exactly those scripts.
        final generated =
            nativeGenerated ??
            await lean(
              c,
              run: false,
              searchScriptsFrom: p.join(dir, searchScriptsFile),
            );
        printDiagnostics([
          for (final d in generated.diagnostics)
            if (d.severity != Severity.info || showInfo) d,
        ]);
        hasErrors |= generated.diagnostics.any((d) => d.isError);
        final v = verifyOffline(
          modules: c.elaboration.modules,
          outputs: [
            for (final o in generated.outputs)
              if (o.proofLangModule.isNotEmpty) o,
          ],
          typeOf: (r) => c.environment[r]?.type,
          identity: c.environment.identity,
          projectionOf: c.environment.projection,
          dir: dir,
          trustElaboration: strict && argResults!['trust-elaboration'] as bool,
        );
        for (final n in v.notes) {
          // Stdout stays one JSON document in JSON mode.
          (argResults!['format'] == 'json' ? err : out).writeln('note: $n');
        }
        records.addAll(v.records);
        modules += generated.outputs.length;
        // Beside Lean's records, which it must not replace (since 0.51.0:
        // `prooflang obligations` reads both).
        _saveRecords(c.graph.root, v.records, native: true);
        continue;
      }
      final LeanBuildResult result;
      try {
        final mathlib = locateMathlib(c);
        out.writeln(
          'Mathlib: ${mathlib.workspace} (${mathlib.source.description})',
        );
        result = await lean(
          c,
          run: true,
          mathlib: mathlib,
          certify: certify,
          explain: argResults!['explain'] as bool,
          incremental: argResults!['incremental'] as bool,
        );
      } on LeanSetupError catch (e) {
        err.writeln('prooflang: $e');
        return false;
      }
      printDiagnostics([
        for (final d in result.diagnostics)
          if (d.severity != Severity.info || showInfo) d,
      ]);
      hasErrors |= result.diagnostics.any((d) => d.isError);
      records.addAll(result.records);
      compiled += result.compiled;
      reused += result.reused;
      modules += result.outputs.length;
      _saveRecords(c.graph.root, result.records);
      if (result.certificateError != null) {
        err.writeln(
          'prooflang: no certificate written: ${result.certificateError}',
        );
        hasErrors = true;
      } else if (result.certified != null) {
        out.writeln(
          'Certificate: ${result.certified} obligation(s) in '
          '${certificateDir(leanOutputDir(c.graph.root))}',
        );
      }
    }

    final counts = {
      for (final s in VerificationStatus.values)
        s: records.where((r) => r.status == s).length,
    };
    if (argResults!['format'] == 'json') {
      out.writeln(
        const JsonEncoder.withIndent('  ').convert({
          'version': 1,
          'records': [for (final r in records) r.toJson()],
          'summary': {for (final e in counts.entries) e.key.name: e.value},
        }),
      );
    } else {
      for (final r in records) {
        final assumed = r.assumedAxioms;
        // Offline, say how the statement was tied to ProofLang when it is
        // the weaker link (the source's elaboration is trusted).
        final link = r.link == StatementLink.source
            ? '  (statement linked by source)'
            : '';
        out.writeln(switch (r.status) {
          VerificationStatus.verified =>
            '✓ verified  ${r.declaration}'
                '${assumed.isEmpty ? '' : '  (assuming axioms: ${assumed.join(', ')})'}'
                '$link'
                '${r.reused ? '  (earlier build)' : ''}',
          VerificationStatus.failed =>
            '✗ failed    ${r.declaration} — ${r.reason}',
          VerificationStatus.open => '○ open      ${r.declaration} — no proof',
        });
      }
      final linked = records.where((r) => r.link == StatementLink.hash).length;
      out.writeln(
        '$modules module${modules == 1 ? '' : 's'}, ${records.length} '
        'obligation${records.length == 1 ? '' : 's'}: '
        '${counts[VerificationStatus.verified]} verified, '
        '${counts[VerificationStatus.failed]} failed, '
        '${counts[VerificationStatus.open]} open '
        '${offline ? '(ProofLang kernel, no Lean; $linked statement(s) linked by hash).' : '(Lean: $compiled compiled, $reused cached).'}',
      );
    }
    if (hasErrors) return false;
    return !strict ||
        records.every((r) => r.status == VerificationStatus.verified);
  }

  /// Writes [records] to the project's records file: Lean's
  /// ([recordsPath]), or with [native] those of a build or verification
  /// without Lean ([nativeRecordsPath]).
  void _saveRecords(
    String root,
    List<VerificationRecord> records, {
    bool native = false,
  }) {
    final sorted = [...records]
      ..sort((a, b) => a.declaration.compareTo(b.declaration));
    final file = File(native ? nativeRecordsPath(root) : recordsPath(root))
      ..parent.createSync(recursive: true);
    file.writeAsStringSync(
      '${const JsonEncoder.withIndent('  ').convert({
        'version': 1,
        'records': [for (final r in sorted) r.toJson()],
      })}\n',
    );
  }
}

/// `prooflang compile <file> --target lean`: print the generated Lean.
final class CompileCommand extends _LeanCommand {
  @override
  final name = 'compile';

  @override
  final description = 'Print the code generated for one source file.';

  CompileCommand(super.out, super.err) {
    argParser.addOption(
      'target',
      allowed: ['lean'],
      defaultsTo: 'lean',
      help: 'Target language.',
    );
  }

  @override
  String get invocation => 'prooflang compile <file> --target lean';

  @override
  Future<bool> run() async {
    final rest = argResults!.rest;
    if (rest.length != 1) usageException('Give exactly one source file.');
    final compilations = frontEnd(rest);
    if (compilations == null) return false;
    final c = compilations.single;
    final path = p.normalize(rest.single);
    final module = c.moduleForPath(path);
    if (module == null) return false;
    final codegen = LeanCodegen(
      typeOf: (r) => c.environment[r]?.type,
      structureOf: c.environment.structure,
      externOf: c.environment.extern,
      unfoldingOf: c.environment.anyUnfolding,
      planner: ProofPlanner(),
      extraImports: c.graph.config?.leanImports ?? const [],
    );
    // Modules before this one are generated too, so direct resolution sees
    // the theorems they state, exactly as in a build.
    LeanModuleOutput? target;
    for (final m in c.elaboration.modules) {
      final generated = codegen.generate(
        m,
        sourcePath: c.graph[m.name]!.parsed.file.uri,
      );
      if (m.name == module.name) target = generated;
    }
    out.write(target!.text);
    return true;
  }
}

/// `prooflang export-lean [paths] [-o dir]`: write the Lake project only.
final class ExportLeanCommand extends _LeanCommand {
  @override
  final name = 'export-lean';

  @override
  final description = 'Generate the Lean 4 Lake project without running Lean.';

  ExportLeanCommand(super.out, super.err);

  @override
  String get invocation => 'prooflang export-lean [<file-or-directory>...]';

  @override
  Future<bool> run() async {
    final paths = argResults!.rest.isEmpty ? ['.'] : argResults!.rest;
    final compilations = frontEnd(paths);
    if (compilations == null) return false;
    for (final c in compilations) {
      try {
        // Exporting does not run Lean, so a missing Mathlib is not an error:
        // the project then gets a plain lakefile (`lake update` fetches
        // Mathlib). `locate` only throws when nothing was set or found; an
        // explicit setting with the wrong version still fails when written.
        MathlibLocation? mathlib;
        try {
          mathlib = locateMathlib(c);
        } on LeanSetupError {
          out.writeln(
            'note: no shared Mathlib found; the project will fetch its own '
            'with `lake update`',
          );
        }
        final result = await lean(c, run: false, mathlib: mathlib);
        out.writeln(
          'Wrote ${result.outputs.length} Lean module(s) to '
          '${leanOutputDir(c.graph.root)}',
        );
      } on LeanSetupError catch (e) {
        err.writeln('prooflang: $e');
        return false;
      }
    }
    return true;
  }
}

/// `prooflang explain <name> [paths]`: a declaration's statement, identity,
/// dependencies, generated Lean and last verification record.
final class ExplainCommand extends _LeanCommand {
  @override
  final name = 'explain';

  @override
  final description =
      'Explain a declaration: statement, hash, dependencies, Lean, status.';

  ExplainCommand(super.out, super.err);

  @override
  String get invocation => 'prooflang explain <name> [<file-or-directory>...]';

  @override
  Future<bool> run() async {
    final rest = argResults!.rest;
    if (rest.isEmpty) usageException('Give the name of a declaration.');
    final wanted = rest.first;
    final compilations = frontEnd(rest.length > 1 ? rest.sublist(1) : ['.']);
    if (compilations == null) return false;

    final matches = <(Compilation, IrModule, IrDecl)>[];
    for (final c in compilations) {
      for (final m in c.elaboration.modules) {
        for (final d in m.decls) {
          if (d.ref.name == wanted || d.ref.qualified == wanted) {
            matches.add((c, m, d));
          }
        }
      }
    }
    if (matches.isEmpty) {
      err.writeln("prooflang: no declaration named '$wanted'");
      return false;
    }
    if (matches.length > 1) {
      err.writeln("prooflang: '$wanted' is ambiguous:");
      for (final (_, _, d) in matches) {
        err.writeln('  ${d.ref.qualified}');
      }
      return false;
    }
    final (c, module, decl) = matches.single;
    final printer = IrPrinter(implicitArity: c.environment.implicitArity);
    final deps = dependenciesOf(decl, c.environment);
    out.writeln('${_kind(decl)} ${decl.ref.qualified}');
    final statement = switch (decl) {
      IrTheorem(:final context, :final statement) ||
      IrAxiom(
        :final context,
        :final statement,
      ) => printer.sequent(context, statement),
      IrLaw(:final params, :final statement) => printer.sequent(
        params,
        statement,
      ),
      IrDefinition(:final params, :final type) => () {
        final (ctx, names) = printer.context(params);
        return '($ctx) : ${printer.term(type, names)}';
      }(),
      IrExtern(
        :final params,
        :final type,
        :final leanName,
        :final value,
        :final projection,
        :final levelParams,
      ) =>
        () {
          final (ctx, names) = printer.context(params);
          final unfolding = value == null
              ? ''
              : ', unfolds to ${printer.term(value, names)}';
          final projects = projection == null
              ? ''
              : ', projects field ${projection.field + 1} of '
                    '${projection.constructor.name}';
          final levels = levelParams.isEmpty
              ? ''
              : '.{${levelParams.join(', ')}}';
          return '($ctx) : ${printer.term(type, names)}  = Lean '
              '$leanName$levels$projects$unfolding';
        }(),
      IrStructure(:final fields) => fields.map((f) => f.name).join(', '),
      IrInductive(:final constructors) =>
        constructors.map((c) => c.name).join(' | '),
      IrCoercion(:final function, :final source, :final target) =>
        '${function.name}: ${printer.term(source)} → ${printer.term(target)}',
      IrInstance(:final target) => printer.term(target),
    };
    out.writeln('  statement:  $statement');
    out.writeln('  hash:       ${module.hashes[decl.ref]}');
    final depList = deps.statementDeps.map((r) => r.qualified).toList()..sort();
    out.writeln(
      '  depends on: ${depList.isEmpty ? '(nothing)' : depList.join(', ')}',
    );
    if (decl is IrTheorem) {
      out.writeln(
        '  proof:      ${switch (decl.proof) {
          null => 'none (open obligation)',
          IrStrategyProof(:final name) => 'strategy $name',
          IrTacticProof() => 'Lean tactics (by:)',
          IrCalcProof(:final ops) => 'calculation: ${ops.length} link(s)',
          // Every step in order (since 0.25.0: `intro`, `obtain`, `use` too).
          IrStructuredProof(:final steps) => 'structured: ${steps.length} step(s) (${steps.map(_describeStep).join(', ')}), '
              'then the goal',
          IrCasesProof(:final name) => 'by cases on $name, two branches',
          IrSplitProof(:final iff) => 'split into two parts (${iff ? '↔' : '∧'})',
          IrInductionProof(:final predecessor) => 'by induction: zero, then succ $predecessor',
          IrStrongInductionProof(:final hypothesis) => 'by strong induction ($hypothesis: every smaller number)',
          IrShapeCasesProof(:final cases) => 'by cases on a number, ${cases.length} shapes',
          IrStructuralInductionProof(:final inductive, :final cases) => 'by induction on ${inductive.name}, ${cases.length} cases',
          IrMutualInductionProof(:final inductive, :final cases) => 'by mutual induction on ${inductive.name}, ${cases.length} cases',
        }}',
      );
    }

    // The generated Lean for exactly this declaration, from the source map.
    final codegen = LeanCodegen(
      typeOf: (r) => c.environment[r]?.type,
      structureOf: c.environment.structure,
      externOf: c.environment.extern,
      unfoldingOf: c.environment.anyUnfolding,
      planner: ProofPlanner(),
    );
    LeanModuleOutput? generated;
    for (final m in c.elaboration.modules) {
      final g = codegen.generate(
        m,
        sourcePath: c.graph[m.name]!.parsed.file.uri,
      );
      if (m.name == module.name) generated = g;
    }
    final leanName = LeanNames.declaration(decl.ref);
    final lines = generated!.text.split('\n');
    for (final e in generated.sourceMap.entries) {
      if (e.declaration == leanName && e.kind.name == 'declaration') {
        out.writeln('  Lean:');
        for (var i = e.leanStartLine; i <= e.leanEndLine; i++) {
          out.writeln('    ${lines[i - 1]}');
        }
      }
    }

    final records = File(recordsPath(c.graph.root));
    if (records.existsSync()) {
      final j = jsonDecode(records.readAsStringSync()) as Map;
      for (final r in (j['records'] as List).cast<Map<String, Object?>>()) {
        final record = VerificationRecord.fromJson(r);
        if (record.declaration == decl.ref.qualified ||
            record.declaration.startsWith('${decl.ref.qualified}.')) {
          out.writeln(
            '  status:     ${record.declaration}: ${record.status.name}'
            '${record.reason == null ? '' : ' — ${record.reason}'}'
            '${record.axioms.isEmpty ? '' : ' (axioms: ${record.axioms.join(', ')})'}',
          );
        }
      }
    } else {
      out.writeln('  status:     not built yet (run `prooflang build`)');
    }
    return true;
  }

  /// One step of a structured proof, briefly (`have h`, `intro ε, hε`,
  /// `obtain N, hN`, `use`). For `explain`'s proof line.
  static String _describeStep(IrProofStep s) => switch (s) {
    IrHave(:final name) => 'have $name',
    IrIntro(:final entries) =>
      'intro ${entries.map((e) => e.binder.name).join(', ')}',
    IrObtain(:final witness, :final hypotheses) =>
      'obtain $witness, ${hypotheses.join(', ')}',
    IrUse() => 'use',
    IrSuppose(:final entry) => 'suppose ${entry.binder.name}',
  };

  static String _kind(IrDecl d) => switch (d) {
    IrDefinition() => 'definition',
    IrTheorem() => 'theorem',
    IrAxiom() => 'axiom',
    IrLaw() => 'law',
    IrExtern() => 'extern',
    IrStructure(isClass: true) => 'class',
    IrStructure() => 'structure',
    IrInductive() => 'inductive',
    IrCoercion() => 'coercion',
    IrInstance() => 'instance',
  };
}
