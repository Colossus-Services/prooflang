// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:async';
import 'dart:collection';
import 'dart:convert';
import 'dart:io';

import 'package:crypto/crypto.dart';
import 'package:path/path.dart' as p;

import '../diagnostics/diagnostic.dart';
import '../diagnostics/diagnostic_codes.dart';
import '../ir/ir_decl.dart';
import '../ir/ir_term.dart';
import '../proof/proof_planner.dart';
import '../source/source_file.dart';
import 'certificate_export.dart';
import 'lean_codegen.dart';
import 'lean_driver.dart';
import 'lean_messages.dart';
import 'lean_names.dart';
import 'lean_project.dart';
import 'prooflang_search_source.dart';
import 'source_map.dart';
import 'toolchain.dart';
import 'verification.dart';

final class LeanBuildOptions {
  /// Where the Lake project is written (`generated/lean`).
  final String outputDir;

  /// An existing workspace's `.lake/packages` with a built Mathlib at the
  /// pinned revision (see [LeanProjectWriter]).
  final String? sharedPackages;

  /// False: generate the project only (`export-lean`), do not run Lean.
  final bool runLean;
  final Duration timeout;
  final int parallelism;
  final List<String> extraImports;

  /// Also export a proof certificate for the verified obligations
  /// (`generated/certificate/`), which `verify --offline` checks with
  /// ProofLang's kernel, without Lean.
  final bool certify;

  /// Read the search scripts from this file instead of the project's own
  /// store, and never write them: `verify --offline` regenerates with the
  /// scripts the certified build used.
  final String? searchScriptsFrom;

  /// `--explain` (since 0.37.0): a Lean error in a claim's portfolio lists
  /// the alternatives Lean tried there.
  final bool explain;

  const LeanBuildOptions({
    required this.outputDir,
    this.sharedPackages,
    this.runLean = true,
    this.timeout = const Duration(minutes: 10),
    this.parallelism = 4,
    this.extraImports = const [],
    this.certify = false,
    this.searchScriptsFrom,
    this.explain = false,
  });
}

final class LeanBuildResult {
  final List<LeanModuleOutput> outputs;
  final List<VerificationRecord> records;
  final List<Diagnostic> diagnostics;

  /// Modules whose Lean result came from the cache rather than a run.
  final int reused;
  final int compiled;

  /// With [LeanBuildOptions.certify]: how many obligations the exported
  /// certificate covers, or why exporting failed.
  final int? certified;
  final String? certificateError;

  /// The search scripts code generation replayed (what a certificate of
  /// [outputs] must ship).
  final Map<String, String> scriptsUsed;

  LeanBuildResult({
    required this.outputs,
    required this.records,
    required this.diagnostics,
    this.reused = 0,
    this.compiled = 0,
    this.certified,
    this.certificateError,
    this.scriptsUsed = const {},
  });
}

/// Generates Lean for [modules] (in dependency order), writes the Lake
/// project, and — unless [LeanBuildOptions.runLean] is false — compiles
/// every module and applies the verification rules.
///
/// [sources] maps each module name to its ProofLang file (for positions).
Future<LeanBuildResult> buildLean({
  required List<IrModule> modules,
  required Map<String, SourceFile> sources,
  required IrTerm? Function(ConstRef ref) typeOf,
  required IrStructure? Function(ConstRef ref) structureOf,
  required IrExtern? Function(ConstRef ref) externOf,
  required LeanBuildOptions options,
}) async {
  final planner = ProofPlanner();
  final searchCache = options.searchScriptsFrom != null
      ? _SearchScriptCache.loadFile(options.searchScriptsFrom!)
      : _SearchScriptCache.load(options.outputDir);
  // What code generation replays (the store grows during the build).
  final scriptsUsed = Map<String, String>.of(searchCache.scripts);
  final codegen = LeanCodegen(
    typeOf: typeOf,
    structureOf: structureOf,
    externOf: externOf,
    planner: planner,
    extraImports: options.extraImports,
    knownSearchScripts: searchCache.scripts,
  );
  final outputs = [
    for (final m in modules)
      codegen.generate(m, sourcePath: sources[m.name]!.uri),
  ];
  // The search tactic's module, compiled first (its dependents wait on it
  // like on any import) but never verified: it holds no ProofLang
  // declarations.
  final support =
      outputs.any((o) => o.generatedImports.contains(LeanNames.searchModule))
      ? _searchSupportOutput()
      : null;
  final allOutputs = [?support, ...outputs];
  LeanProjectWriter(
    options.outputDir,
    sharedPackages: options.sharedPackages,
  ).write(allOutputs);

  final diagnostics = <Diagnostic>[...codegen.diagnostics];
  if (!options.runLean) {
    return LeanBuildResult(
      outputs: outputs,
      records: const [],
      diagnostics: diagnostics,
      scriptsUsed: scriptsUsed,
    );
  }

  final declaredAxioms = {
    for (final m in modules)
      for (final d in m.decls)
        if (d is IrAxiom) LeanNames.declaration(d.ref),
  };
  final driver = LeanDriver(options.outputDir, timeout: options.timeout);
  final cache = _BuildCache.load(options.outputDir);
  final pool = _Pool(options.parallelism);
  final keys = <String, String>{};
  final futures = <String, Future<ModuleCompileResult>>{};
  var reused = 0;
  var compiled = 0;

  for (final out in allOutputs) {
    // The key covers the module's text, the keys of what it imports (so a
    // change anywhere upstream invalidates it) and the toolchain identity.
    final key = sha256
        .convert(
          utf8.encode(
            [
              LeanToolchain.identity,
              out.text,
              for (final i in out.generatedImports) keys[i] ?? '',
            ].join('\u0000'),
          ),
        )
        .toString();
    keys[out.leanModule] = key;
    final importsDone = [
      for (final i in out.generatedImports)
        if (futures[i] case final f?) f.then((r) => (i, r)),
    ];
    futures[out.leanModule] = () async {
      for (final (name, r) in await Future.wait(importsDone)) {
        if (!r.producedOlean) {
          return ModuleCompileResult(
            messages: const [],
            exitCode: -1,
            failedImport: name,
          );
        }
      }
      final cached = cache.lookup(out.leanModule, key);
      if (cached != null &&
          (!cached.producedOlean ||
              File(driver.oleanPathOf(out)).existsSync())) {
        reused++;
        return cached;
      }
      final r = await pool.run(() => driver.compile(out));
      compiled++;
      cache.store(out.leanModule, key, r);
      return r;
    }();
  }

  // The support module has no ProofLang source, so it is never verified:
  // if it fails, say why at each module that uses it (they themselves only
  // report a failed import).
  if (support != null) {
    try {
      final r = await futures[support.leanModule]!;
      if (!r.producedOlean) {
        final error = r.messages.where((m) => m.isError).firstOrNull;
        final why = error == null
            ? (r.timedOut ? 'Lean timed out' : 'exit code ${r.exitCode}')
            : 'line ${error.line}: ${error.text.trim().split('\n').first}';
        for (final out in outputs) {
          if (!out.generatedImports.contains(support.leanModule)) continue;
          diagnostics.add(
            Diagnostic(
              LeanCodes.leanError,
              sources[out.proofLangModule]!.span(0, 0),
              "Lean: the 'strategy search' support module failed to compile "
              '($why)',
            ),
          );
        }
      }
    } on LeanSetupError {
      // Reported for each module below.
    }
  }

  final records = <VerificationRecord>[];
  for (final out in outputs) {
    final ModuleCompileResult result;
    try {
      result = await futures[out.leanModule]!;
    } on LeanSetupError catch (e) {
      diagnostics.add(
        Diagnostic(
          LeanCodes.toolchainUnavailable,
          sources[out.proofLangModule]!.span(0, 0),
          e.message,
        ),
      );
      continue;
    }
    final v = verifyModule(
      out,
      result,
      source: sources[out.proofLangModule]!,
      declaredAxioms: declaredAxioms,
      explain: options.explain,
    );
    records.addAll(v.records);
    diagnostics.addAll(v.diagnostics);
    searchCache.addAll(v.foundScripts);
  }
  cache.save();
  searchCache.save();
  int? certified;
  String? certificateError;
  if (options.certify) {
    try {
      certified = await exportCertificate(
        projectDir: options.outputDir,
        leanPath: await driver.leanPath(),
        outputs: outputs,
        records: records,
        scriptsUsed: scriptsUsed,
        // A mutual group links offline all at once: every member is
        // exported, whichever the verified theorems mention.
        alsoExport: [
          for (final m in modules)
            for (final d in m.decls)
              if (d is IrDefinition && d.mutual) LeanNames.declaration(d.ref),
        ],
      );
    } on CertificateExportError catch (e) {
      certificateError = e.message;
    } on LeanSetupError catch (e) {
      certificateError = e.message;
    }
  }
  return LeanBuildResult(
    outputs: outputs,
    records: records,
    diagnostics: diagnostics,
    reused: reused,
    compiled: compiled,
    scriptsUsed: scriptsUsed,
    certified: certified,
    certificateError: certificateError,
  );
}

/// The `prooflang_search` support module. Its source is embedded
/// ([proofLangSearchSource]), so this works in a compiled executable too.
LeanModuleOutput _searchSupportOutput() {
  return LeanModuleOutput(
    proofLangModule: '',
    leanModule: LeanNames.searchModule,
    path: LeanNames.searchModuleFile,
    text: proofLangSearchSource,
    sourceMap: LeanSourceMap(const []),
    audits: const [],
    generatedImports: const [],
  );
}

/// Scripts `strategy search` found, by obligation id (the semantic hash of
/// the sequent), in `<project>/.prooflang-search.json`. Unlike the build
/// cache, an entry survives edits to the module: the same goal anywhere
/// replays its script first ([LeanCodegen.knownSearchScripts]), and the
/// search runs again only if the replay fails. Scripts are only hints —
/// Lean checks the replay like any proof — so a stale entry costs time,
/// never soundness. Entries from another toolchain are discarded.
final class _SearchScriptCache {
  static const _version = 1;

  final String path;

  /// Obligation id → found script; never shrinks within a build (a
  /// replayed script logs nothing, and must stay stored).
  final Map<String, String> scripts;
  bool _changed = false;

  _SearchScriptCache(this.path, this.scripts);

  factory _SearchScriptCache.load(String dir) =>
      _SearchScriptCache.loadFile(p.join(dir, '.prooflang-search.json'));

  /// From [path]; a missing or unreadable file is an empty store.
  factory _SearchScriptCache.loadFile(String path) {
    final file = File(path);
    try {
      final j = jsonDecode(file.readAsStringSync()) as Map<String, Object?>;
      if (j['version'] == _version &&
          j['toolchain'] == LeanToolchain.identity) {
        // Copied eagerly (not a lazy `cast` view), so a malformed entry
        // fails here, inside the `try`, and the cache starts empty.
        return _SearchScriptCache(
          file.path,
          Map<String, String>.from(j['scripts'] as Map),
        );
      }
    } on Object {
      // Missing or unreadable: start empty.
    }
    return _SearchScriptCache(file.path, {});
  }

  void addAll(Map<String, String> found) {
    for (final MapEntry(:key, :value) in found.entries) {
      if (scripts[key] != value) {
        scripts[key] = value;
        _changed = true;
      }
    }
  }

  void save() {
    if (!_changed) return;
    final file = File(path);
    file.parent.createSync(recursive: true);
    // Sorted, so the file is stable across builds.
    final sorted = Map.fromEntries(
      scripts.entries.toList()..sort((a, b) => a.key.compareTo(b.key)),
    );
    file.writeAsStringSync(
      const JsonEncoder.withIndent('  ').convert({
        'version': _version,
        'toolchain': LeanToolchain.identity,
        'scripts': sorted,
      }),
    );
  }
}

/// Lean results by module and content key, in `<project>/.prooflang-build.json`.
/// A hit means "this exact text, against these exact dependencies and this
/// toolchain, was already checked" — so the messages (and hence the
/// verdict) are reproduced without running Lean again.
final class _BuildCache {
  static const _version = 1;

  final String path;
  final Map<String, Object?> _entries;

  _BuildCache(this.path, this._entries);

  factory _BuildCache.load(String dir) {
    final file = File(p.join(dir, '.prooflang-build.json'));
    try {
      final j = jsonDecode(file.readAsStringSync()) as Map<String, Object?>;
      if (j['version'] == _version) {
        return _BuildCache(file.path, (j['modules'] as Map).cast());
      }
    } on Object {
      // Missing or unreadable: start empty.
    }
    return _BuildCache(file.path, {});
  }

  ModuleCompileResult? lookup(String module, String key) {
    final e = _entries[module];
    if (e is! Map || e['key'] != key) return null;
    return ModuleCompileResult(
      messages: [
        for (final m in e['messages'] as List)
          LeanMessage.fromJson((m as Map).cast()),
      ],
      exitCode: e['exitCode'] as int,
    );
  }

  void store(String module, String key, ModuleCompileResult r) {
    // A timeout says nothing about the module; never cache it.
    if (r.timedOut) {
      _entries.remove(module);
      return;
    }
    _entries[module] = {
      'key': key,
      'exitCode': r.exitCode,
      'messages': [for (final m in r.messages) m.toJson()],
    };
  }

  void save() {
    final sorted = SplayTreeMap<String, Object?>.of(_entries);
    File(path).writeAsStringSync(
      '${const JsonEncoder.withIndent('  ').convert({'version': _version, 'modules': sorted})}\n',
    );
  }
}

/// Limits how many Lean processes run at once.
final class _Pool {
  final int size;
  int _running = 0;
  final Queue<Completer<void>> _waiting = Queue();

  _Pool(this.size);

  Future<T> run<T>(Future<T> Function() task) async {
    if (_running >= size) {
      final c = Completer<void>();
      _waiting.add(c);
      await c.future;
    }
    _running++;
    try {
      return await task();
    } finally {
      _running--;
      if (_waiting.isNotEmpty) _waiting.removeFirst().complete();
    }
  }
}
