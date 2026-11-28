// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:meta/meta.dart';
import 'package:path/path.dart' as p;

import '../diagnostics/diagnostic.dart';
import '../diagnostics/diagnostic_codes.dart';
import '../source/source_file.dart';
import '../syntax/parser.dart';

/// Reads files for the module loader. Injected so the semantic layer stays
/// free of `dart:io` (and testable with in-memory projects); the CLI passes
/// a file-system implementation.
abstract interface class SourceProvider {
  /// The text of [path], or null if it does not exist.
  String? read(String path);
}

/// An in-memory [SourceProvider], keyed by normalized path.
final class MemorySourceProvider implements SourceProvider {
  final Map<String, String> files;

  MemorySourceProvider(Map<String, String> files)
    : files = {for (final e in files.entries) p.normalize(e.key): e.value};

  @override
  String? read(String path) => files[p.normalize(path)];
}

/// The `prooflang.toml` settings the compiler uses (`doc/lean_backend.md` §3).
@immutable
final class ProjectConfig {
  final String name;
  final int edition;
  final String? leanToolchain;
  final String? mathlib;

  /// `[lean] packages`: a shared `.lake/packages` holding a built Mathlib
  /// (relative paths are relative to the project root).
  final String? leanPackages;

  /// `[lean] imports`: extra Mathlib modules for every generated file, as a
  /// comma-separated string (the TOML subset has no arrays), for lemmas that
  /// hand-written `by:` blocks use beyond the default imports.
  final List<String> leanImports;

  const ProjectConfig({
    required this.name,
    this.edition = 1,
    this.leanToolchain,
    this.mathlib,
    this.leanPackages,
    this.leanImports = const [],
  });

  /// Parses the TOML subset ProofLang uses: `[section]` headers and
  /// `key = "string" | integer | true | false` lines, with `#` comments.
  /// Anything else is a [FormatException] naming the line, rather than being
  /// silently ignored.
  factory ProjectConfig.parse(String text, {required String defaultName}) {
    final values = <String, Object>{};
    var section = '';
    final lines = text.split(RegExp(r'\r?\n'));
    for (var i = 0; i < lines.length; i++) {
      final line = _stripComment(lines[i]).trim();
      if (line.isEmpty) continue;
      final header = RegExp(r'^\[([A-Za-z0-9_.-]+)\]$').firstMatch(line);
      if (header != null) {
        section = header.group(1)!;
        continue;
      }
      final kv = RegExp(r'^([A-Za-z0-9_-]+)\s*=\s*(.+)$').firstMatch(line);
      if (kv == null) {
        throw FormatException('prooflang.toml line ${i + 1}: cannot parse');
      }
      final raw = kv.group(2)!.trim();
      final Object value;
      if (raw.startsWith('"') && raw.endsWith('"') && raw.length >= 2) {
        value = raw.substring(1, raw.length - 1);
      } else if (int.tryParse(raw) case final n?) {
        value = n;
      } else if (raw == 'true' || raw == 'false') {
        value = raw == 'true';
      } else {
        throw FormatException(
          'prooflang.toml line ${i + 1}: unsupported value $raw',
        );
      }
      values[section.isEmpty ? kv.group(1)! : '$section.${kv.group(1)}'] =
          value;
    }
    return ProjectConfig(
      name: (values['project.name'] as String?) ?? defaultName,
      edition: (values['project.edition'] as int?) ?? 1,
      leanToolchain: values['lean.toolchain'] as String?,
      mathlib: values['lean.mathlib'] as String?,
      leanPackages: values['lean.packages'] as String?,
      leanImports: [
        for (final s in ((values['lean.imports'] as String?) ?? '').split(','))
          if (s.trim().isNotEmpty) s.trim(),
      ],
    );
  }

  static String _stripComment(String line) {
    var inString = false;
    for (var i = 0; i < line.length; i++) {
      final c = line[i];
      if (c == '"') inString = !inString;
      if (c == '#' && !inString) return line.substring(0, i);
    }
    return line;
  }
}

/// A parsed module and the modules it imports (resolved).
@immutable
final class LoadedModule {
  final String name;
  final String path;
  final ParseResult parsed;

  /// Names of the imported modules that resolved, in import order.
  final List<String> imports;

  LoadedModule({
    required this.name,
    required this.path,
    required this.parsed,
    required List<String> imports,
  }) : imports = List.unmodifiable(imports);
}

/// The result of loading: modules in dependency order (imports first).
@immutable
final class ModuleGraph {
  final String root;
  final ProjectConfig? config;
  final List<LoadedModule> modules;
  final List<Diagnostic> diagnostics;

  ModuleGraph({
    required this.root,
    required this.config,
    required List<LoadedModule> modules,
    required List<Diagnostic> diagnostics,
  }) : modules = List.unmodifiable(modules),
       diagnostics = List.unmodifiable(diagnostics);

  LoadedModule? operator [](String name) {
    for (final m in modules) {
      if (m.name == name) return m;
    }
    return null;
  }
}

/// Loads modules starting from entry files, following imports.
///
/// Module naming (`doc/language_spec.md` §2):
/// - in a **project** (a `prooflang.toml` at [root]), a module is named by
///   its path relative to the root, and a header must agree (`PL2001`);
/// - for **loose files** (no project), the header names the module, and the
///   path is the fallback. Imports then resolve among the given files first.
final class ModuleLoader {
  final SourceProvider sources;
  final String root;
  final ProjectConfig? config;

  final DiagnosticSink _sink = DiagnosticSink();
  final Map<String, LoadedModule> _byName = {};

  /// Loose mode only: module name → path of the given entry files.
  final Map<String, String> _looseNames = {};

  ModuleLoader(this.sources, {required this.root, this.config});

  bool get isProject => config != null;

  /// Name a module gets from its path: `A/B.prooflang` → `A.B`.
  String nameFromPath(String path) {
    final rel = p.withoutExtension(p.relative(path, from: root));
    return p.split(rel).join('.');
  }

  String pathForName(String name) =>
      p.join(root, '${p.joinAll(name.split('.'))}.prooflang');

  ModuleGraph load(List<String> entryPaths) {
    final order = <LoadedModule>[];
    final entries = <(String, String)>[]; // (name, path)

    for (final path in entryPaths) {
      final text = sources.read(path);
      if (text == null) continue; // the CLI reports missing paths itself
      var name = nameFromPath(path);
      if (!isProject) {
        final header = parseString(text, uri: path).module.header;
        if (header != null) name = header.name.dotted;
        _looseNames[name] = path;
      }
      entries.add((name, path));
    }

    // Depth-first with an explicit stack of names being visited, so a cycle
    // is reported at the import that closes it, with the whole chain.
    final visiting = <String>[];
    final done = <String>{};

    void visit(String name, String path) {
      if (done.contains(name)) return;
      final text = sources.read(path)!;
      final parsed = parse(SourceFile(p.relative(path), text));
      final header = parsed.module.header;
      if (isProject && header != null && header.name.dotted != name) {
        _sink.add(
          Diagnostic(
            SemanticCodes.moduleNameMismatch,
            header.name.span,
            "module header '${header.name.dotted}' does not match the file "
            "path, which names module '$name'",
            hints: ["write 'module $name' or move the file"],
          ),
        );
      }
      visiting.add(name);
      final resolved = <String>[];
      // `import lean …` names a Lean module, for the generated Lean only.
      for (final imp in parsed.module.imports.where((i) => !i.isLean)) {
        final target = imp.name.dotted;
        final cycleStart = visiting.indexOf(target);
        if (cycleStart >= 0) {
          final chain = [...visiting.sublist(cycleStart), target].join(' → ');
          _sink.add(
            Diagnostic(
              SemanticCodes.importCycle,
              imp.span,
              'import cycle: $chain',
              hints: ['move the shared declarations into a separate module'],
            ),
          );
          continue;
        }
        final targetPath = _resolve(target);
        if (targetPath == null) {
          _sink.add(
            Diagnostic(
              SemanticCodes.unknownModule,
              imp.name.span,
              "unknown module '$target'",
              hints: ['expected the file ${p.relative(pathForName(target))}'],
            ),
          );
          continue;
        }
        visit(target, targetPath);
        if (done.contains(target)) resolved.add(target);
      }
      visiting.removeLast();
      final loaded = LoadedModule(
        name: name,
        path: path,
        parsed: parsed,
        imports: resolved,
      );
      _byName[name] = loaded;
      done.add(name);
      order.add(loaded);
    }

    for (final (name, path) in entries) {
      visit(name, path);
    }
    return ModuleGraph(
      root: root,
      config: config,
      modules: order,
      diagnostics: _sink.toList(),
    );
  }

  String? _resolve(String moduleName) {
    final loose = _looseNames[moduleName];
    if (loose != null) return loose;
    final path = pathForName(moduleName);
    return sources.read(path) == null ? null : path;
  }
}
