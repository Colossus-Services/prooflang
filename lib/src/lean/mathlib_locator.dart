// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:meta/meta.dart';
import 'package:path/path.dart' as p;

import 'lean_project.dart';
import 'toolchain.dart';

/// Environment variable naming a shared `.lake/packages` with a built
/// Mathlib.
const leanPackagesEnv = 'PROOFLANG_LEAN_PACKAGES';

/// The folder name a ProofLang Mathlib cache has, derived from the pin so
/// that a newer pin looks for a new folder and older copies stay usable.
String get mathlibCacheFolderName => 'mathlib-${LeanToolchain.mathlibRev}';

/// The operating systems with a distinct cache convention.
enum HostPlatform { macos, linux, windows, other }

/// Where the Mathlib used for verification came from.
enum MathlibSource {
  flag('--lean-packages'),
  environment(leanPackagesEnv),
  projectConfig('prooflang.toml [lean] packages'),
  automatic('found automatically');

  final String description;

  const MathlibSource(this.description);
}

@immutable
final class MathlibLocation {
  /// The workspace's `.lake/packages` (what Lake's `packagesDir` points at).
  final String packagesDir;
  final MathlibSource source;

  /// Automatic locations that held a Mathlib of another version and were
  /// skipped (reported, so a stale copy is never silently ignored).
  final List<String> skipped;

  MathlibLocation(
    this.packagesDir,
    this.source, {
    List<String> skipped = const [],
  }) : skipped = List.unmodifiable(skipped);

  /// The workspace folder (the parent of `.lake/packages`).
  String get workspace => p.dirname(p.dirname(packagesDir));
}

/// Finds the shared Mathlib for a build.
///
/// Explicit settings come first and are used as given (a wrong version is
/// then an error when the project is written, as before):
/// 1. `--lean-packages`, 2. `PROOFLANG_LEAN_PACKAGES`,
/// 3. `prooflang.toml` `[lean] packages`.
///
/// Otherwise these workspaces are tried, platform-native first, each named
/// `<cache>/prooflang/mathlib-<pin>` and used if it holds the pinned
/// Mathlib (a different version is skipped with a note):
/// - macOS: `~/Library/Caches`, then `$XDG_CACHE_HOME`, then `~/.cache`;
/// - Linux and others: `$XDG_CACHE_HOME`, then `~/.cache`;
/// - Windows: `%LOCALAPPDATA%`.
///
/// The platform, environment and home are parameters so tests can check
/// every platform's order on any machine.
final class MathlibLocator {
  final HostPlatform platform;
  final Map<String, String> environment;
  final String? home;

  /// Validates a candidate; defaults to [mathlibWorkspaceProblem].
  final String? Function(String packagesDir) problemOf;

  /// Whether a directory exists; candidates that don't are not reported.
  final bool Function(String path) exists;

  MathlibLocator({
    required this.platform,
    required this.environment,
    required this.home,
    required this.exists,
    this.problemOf = mathlibWorkspaceProblem,
  });

  /// The automatic candidates, in search order, as workspace folders.
  List<String> automaticCandidates() => [
    for (final folder in _cacheFolders())
      p.join(folder, mathlibCacheFolderName),
  ];

  /// Where ProofLang keeps its own Lean programs compiled (since 0.161.0,
  /// `CompiledScripts`): in the first of its cache folders, or null where the
  /// machine names none.
  String? get compiledScriptsFolder => switch (_cacheFolders()) {
    [final first, ...] => p.join(first, 'scripts'),
    _ => null,
  };

  /// ProofLang's folders in the platform's caches, in search order. For
  /// [automaticCandidates] and [compiledScriptsFolder].
  List<String> _cacheFolders() {
    String? under(String? base) =>
        base == null || base.isEmpty ? null : p.join(base, 'prooflang');
    final xdg = under(environment['XDG_CACHE_HOME']);
    final dotCache = home == null ? null : under(p.join(home!, '.cache'));
    final candidates = switch (platform) {
      HostPlatform.macos => [
        if (home != null) under(p.join(home!, 'Library', 'Caches')),
        xdg,
        dotCache,
      ],
      HostPlatform.linux || HostPlatform.other => [xdg, dotCache],
      HostPlatform.windows => [under(environment['LOCALAPPDATA'])],
    };
    final seen = <String>{};
    return [
      for (final c in candidates)
        if (c != null && seen.add(p.normalize(c))) c,
    ];
  }

  /// The Mathlib to use, or a [LeanSetupError] listing everything checked.
  MathlibLocation locate({
    String? flag,
    String? configured,
    String? projectRoot,
  }) {
    if (flag != null && flag.isNotEmpty) {
      return MathlibLocation(flag, MathlibSource.flag);
    }
    final env = environment[leanPackagesEnv];
    if (env != null && env.isNotEmpty) {
      return MathlibLocation(env, MathlibSource.environment);
    }
    if (configured != null && configured.isNotEmpty) {
      final path = p.isAbsolute(configured) || projectRoot == null
          ? configured
          : p.join(projectRoot, configured);
      return MathlibLocation(path, MathlibSource.projectConfig);
    }
    final skipped = <String>[];
    final checked = <String>[];
    for (final workspace in automaticCandidates()) {
      final packages = p.join(workspace, '.lake', 'packages');
      checked.add(workspace);
      if (!exists(workspace)) continue;
      final problem = problemOf(packages);
      if (problem == null) {
        return MathlibLocation(
          packages,
          MathlibSource.automatic,
          skipped: skipped,
        );
      }
      skipped.add('$workspace: $problem');
    }
    throw LeanSetupError(
      [
        'no Mathlib ${LeanToolchain.mathlibRev} found. Checked:',
        for (final c in checked) '  $c',
        if (skipped.isNotEmpty) ...[
          'Skipped (unusable):',
          for (final s in skipped) '  $s',
        ],
        'Set one up with `prooflang setup-mathlib` (into the first folder '
            'above; `--list` and `-i` show the choices), or point ProofLang '
            'at an existing one with --lean-packages, \$$leanPackagesEnv or '
            "prooflang.toml [lean] packages (the workspace's .lake/packages).",
      ].join('\n'),
    );
  }
}
