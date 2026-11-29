// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:io';

import 'package:path/path.dart' as p;

import 'lean_project.dart';
import 'mathlib_locator.dart';
import 'toolchain.dart';

/// The files of a ProofLang Mathlib workspace: a Lake project requiring
/// the pinned Mathlib, on the pinned Lean. Written from [LeanToolchain],
/// the single place the pins live.
Map<String, String> mathlibWorkspaceFiles() => {
  'lakefile.toml':
      '''
name = "prooflang_mathlib"

# The shared Mathlib that `prooflang build` and `verify` use, set up by
# `prooflang setup-mathlib`. Its revision is ProofLang's pin.
[[require]]
name = "mathlib"
git = "${LeanToolchain.mathlibGit}"
rev = "${LeanToolchain.mathlibRev}"
''',
  'lean-toolchain': '${LeanToolchain.lean}\n',
};

/// The free space [MathlibSetup] asks for: the prebuilt Mathlib is ~3 GB
/// in the workspace, and its download passes through Mathlib's own cache.
const mathlibRequiredBytes = 8 * 1024 * 1024 * 1024;

/// The state of a Mathlib workspace folder.
sealed class MathlibStatus {
  const MathlibStatus();
}

/// No folder there.
final class MathlibAbsent extends MathlibStatus {
  const MathlibAbsent();
}

/// The pinned Mathlib, with its prebuilt files: usable.
final class MathlibReady extends MathlibStatus {
  const MathlibReady();
}

/// A folder that is not usable as it is ([problem]): another Mathlib
/// version, no Mathlib, or the prebuilt files missing.
final class MathlibUnusable extends MathlibStatus {
  final String problem;

  const MathlibUnusable(this.problem);
}

/// The state of the Mathlib workspace [workspace]. Ready means what
/// [mathlibWorkspaceProblem] accepts (the pinned Mathlib) *and* its
/// prebuilt `Mathlib.olean`: without it, every build would compile
/// Mathlib from source.
MathlibStatus mathlibStatus(String workspace) {
  if (!Directory(workspace).existsSync()) return const MathlibAbsent();
  final packages = p.join(workspace, '.lake', 'packages');
  final problem = mathlibWorkspaceProblem(packages);
  if (problem != null) return MathlibUnusable(problem);
  final olean = p.join(
    packages,
    'mathlib',
    '.lake',
    'build',
    'lib',
    'lean',
    'Mathlib.olean',
  );
  if (!File(olean).existsSync()) {
    return const MathlibUnusable(
      "Mathlib's prebuilt files are missing (`lake exe cache get` did not "
      'run or did not finish)',
    );
  }
  return const MathlibReady();
}

/// The suggested folders for the shared Mathlib on this platform: the
/// locator's automatic candidates, so that what is set up is found by
/// `build` and `verify` without configuration. The first is the default
/// (the platform's native cache folder).
List<String> mathlibSuggestedFolders(MathlibLocator locator) =>
    locator.automaticCandidates();

/// Runs [executable] with [arguments] in [workingDirectory], its output
/// passed through to the user; resolves to its exit code.
typedef ProcessRunner = Future<int> Function(
  String executable,
  List<String> arguments,
  String workingDirectory,
);

/// Sets up the shared Mathlib that ProofLang builds and verifies against
/// (`prooflang setup-mathlib`): writes a Lake workspace requiring the
/// pinned Mathlib into a folder, then has Lake fetch Mathlib (`lake
/// update`) and its prebuilt files (`lake exe cache get`). Nothing is
/// compiled.
///
/// The process runner, the lookup of `lake` and the free-space probe are
/// parameters, so the steps and their failures can be tested without Lean.
final class MathlibSetup {
  final MathlibLocator locator;

  /// Runs Lake (see [ProcessRunner]).
  final ProcessRunner run;

  /// The `lake` executable to use, or null when Lean is not installed.
  final String? Function() findLake;

  /// Free bytes on the volume of a path (its nearest existing ancestor),
  /// or null when unknown.
  final int? Function(String path) freeBytes;

  /// Progress and results.
  final StringSink out;

  MathlibSetup({
    required this.locator,
    required this.run,
    required this.findLake,
    required this.freeBytes,
    required this.out,
  });

  /// The folder [install] uses when none is given: the platform's native
  /// cache folder ([mathlibSuggestedFolders]), or null when there is no
  /// home or cache directory to derive it from.
  String? get defaultFolder => mathlibSuggestedFolders(locator).firstOrNull;

  /// The [n]-th suggested folder (1-based, as [list] numbers them), or
  /// null when there is none: what `--select` installs into.
  String? suggested(int n) {
    final folders = mathlibSuggestedFolders(locator);
    return n >= 1 && n <= folders.length ? folders[n - 1] : null;
  }

  /// Asks where to install (`--interactive`): lists the folders, then
  /// reads a choice with [readLine]. A number picks that folder, Enter the
  /// default, anything else is taken as a folder path; an unknown number
  /// is asked again. Null when the input ends (or there is nothing to pick
  /// and no path is given).
  String? choose(String? Function() readLine) {
    list(howToInstall: false);
    final folders = mathlibSuggestedFolders(locator);
    while (true) {
      out.write(
        folders.isEmpty
            ? 'Folder to install into: '
            : 'Install into [1-${folders.length}], or type a folder '
                  '(Enter: 1): ',
      );
      final line = readLine();
      if (line == null) return null;
      final answer = line.trim();
      if (answer.isEmpty) {
        if (folders.isNotEmpty) return folders.first;
        continue;
      }
      final n = int.tryParse(answer);
      if (n == null) return answer;
      final picked = suggested(n);
      if (picked != null) return picked;
      out.writeln('No folder $n; choose 1 to ${folders.length}.');
    }
  }

  /// Writes the suggested folders, numbered (for `--select`), with their
  /// state, the default first; then, with [howToInstall], the ways to
  /// install into one (left out when [choose] asks right after).
  void list({bool howToInstall = true}) {
    final folders = mathlibSuggestedFolders(locator);
    if (folders.isEmpty) {
      out.writeln(
        'No folder can be suggested on this machine (no home or cache '
        'directory); pass one with --dir.',
      );
      return;
    }
    out.writeln(
      'Folders ProofLang finds a Mathlib ${LeanToolchain.mathlibRev} in, '
      'in search order:',
    );
    for (final (i, folder) in folders.indexed) {
      final state = switch (mathlibStatus(folder)) {
        MathlibAbsent() => 'not set up',
        MathlibReady() => 'ready',
        MathlibUnusable(:final problem) => 'unusable: $problem',
      };
      out.writeln('  [${i + 1}] $folder${i == 0 ? ' (default)' : ''}: $state');
    }
    if (howToInstall) {
      out.writeln(
        'Install into one with `prooflang setup-mathlib --select <n>`, '
        'anywhere with --dir <folder>, or choose with --interactive.',
      );
    }
    final env = locator.environment[leanPackagesEnv];
    if (env != null && env.isNotEmpty) {
      out.writeln(
        'Note: \$$leanPackagesEnv is set ($env), and takes precedence over '
        'these folders.',
      );
    }
  }

  /// Sets up the pinned Mathlib in [folder] (default: [defaultFolder]):
  /// true when it is ready afterwards. A folder already holding it is left
  /// as it is, unless [force]. With [dryRun], only says what it would do.
  Future<bool> install({
    String? folder,
    bool force = false,
    bool dryRun = false,
  }) async {
    final target = folder == null ? defaultFolder : p.absolute(folder);
    if (target == null) {
      out.writeln(
        'prooflang: no default folder on this machine (no home or cache '
        'directory); pass one with --dir.',
      );
      return false;
    }
    final status = mathlibStatus(target);
    if (status is MathlibReady && !force) {
      out.writeln(
        'Mathlib ${LeanToolchain.mathlibRev} is already set up at '
        '$target.',
      );
      _howToUse(target);
      return true;
    }
    if (status is MathlibUnusable) {
      out.writeln(
        'note: $target is not usable yet (${status.problem}); '
        'setting it up there.',
      );
    }
    final lake = findLake();
    if (lake == null) {
      out.writeln(
        'prooflang: Lean is not installed (no `lake` found). Install it with '
        'elan, then run this again:\n  ${_installLeanHint()}\n'
        '(see https://lean-lang.org/install)',
      );
      return false;
    }
    final free = freeBytes(target);
    if (free != null && free < mathlibRequiredBytes) {
      out.writeln(
        'warning: ${_gb(free)} free at $target; Mathlib needs about '
        '${_gb(mathlibRequiredBytes)}.',
      );
    }
    final steps = [
      ['update'],
      ['exe', 'cache', 'get'],
    ];
    if (dryRun) {
      out.writeln(
        'Would set up Mathlib ${LeanToolchain.mathlibRev} at '
        '$target:',
      );
      for (final name in mathlibWorkspaceFiles().keys) {
        out.writeln('  write $name');
      }
      for (final s in steps) {
        out.writeln('  run ${[lake, ...s].join(' ')}');
      }
      return true;
    }
    out.writeln(
      'Setting up Mathlib ${LeanToolchain.mathlibRev} at $target '
      '(downloads ~3 GB of prebuilt files; nothing is compiled).',
    );
    Directory(target).createSync(recursive: true);
    for (final MapEntry(:key, :value) in mathlibWorkspaceFiles().entries) {
      File(p.join(target, key)).writeAsStringSync(value);
    }
    for (final s in steps) {
      out.writeln('\$ ${[p.basename(lake), ...s].join(' ')}');
      final code = await run(lake, s, target);
      if (code != 0) {
        out.writeln(
          'prooflang: `lake ${s.join(' ')}` failed (exit $code); fix the '
          'cause above and run this again (what was downloaded is kept).',
        );
        return false;
      }
    }
    final after = mathlibStatus(target);
    if (after is MathlibUnusable) {
      out.writeln(
        'prooflang: the set-up Mathlib is not usable: '
        '${after.problem}',
      );
      return false;
    }
    out.writeln('Mathlib ${LeanToolchain.mathlibRev} is ready at $target.');
    _howToUse(target);
    return true;
  }

  /// Says whether `build` and `verify` find [folder] by themselves, or how
  /// to point them at it.
  void _howToUse(String folder) {
    final found = mathlibSuggestedFolders(locator)
        .any((f) => p.equals(f, folder));
    if (found) {
      out.writeln('`prooflang build` and `verify` find it automatically.');
      return;
    }
    final packages = p.join(folder, '.lake', 'packages');
    out.writeln(
      'It is not a folder ProofLang looks in by itself; point it there '
      'with one of:\n'
      '  --lean-packages $packages\n'
      '  ${_setEnvHint(packages)}\n'
      '  prooflang.toml: [lean] packages = "$packages"',
    );
  }

  /// How to install Lean (elan) on this platform.
  String _installLeanHint() => switch (locator.platform) {
    HostPlatform.windows =>
      'curl -O --location https://elan.lean-lang.org/elan-init.ps1; '
          'powershell -ExecutionPolicy Bypass -f elan-init.ps1',
    _ => 'curl https://elan.lean-lang.org/elan-init.sh -sSf | sh',
  };

  /// How to set [leanPackagesEnv] to [packages] in this platform's shell.
  String _setEnvHint(String packages) => switch (locator.platform) {
    HostPlatform.windows => 'setx $leanPackagesEnv "$packages"',
    _ => 'export $leanPackagesEnv="$packages"',
  };

  static String _gb(int bytes) =>
      '${(bytes / (1024 * 1024 * 1024)).toStringAsFixed(1)} GB';
}

/// The `lake` to use on this machine: on the PATH, or elan's default
/// install (`~/.elan/bin`, for a shell opened before elan was installed).
/// For the `setup-mathlib` command.
String? hostLake({
  required HostPlatform platform,
  required String? home,
  required Map<String, String> environment,
}) {
  final exe = platform == HostPlatform.windows ? 'lake.exe' : 'lake';
  final separator = platform == HostPlatform.windows ? ';' : ':';
  for (final dir in (environment['PATH'] ?? '').split(separator)) {
    if (dir.isEmpty) continue;
    final candidate = p.join(dir, exe);
    if (File(candidate).existsSync()) return candidate;
  }
  if (home != null) {
    final elan = p.join(home, '.elan', 'bin', exe);
    if (File(elan).existsSync()) return elan;
  }
  return null;
}

/// Free bytes on the volume holding [path] (its nearest existing
/// ancestor), from `df` on macOS and Linux; null elsewhere or when it
/// cannot tell. For the `setup-mathlib` command's space check.
int? hostFreeBytes(String path) {
  if (!(Platform.isMacOS || Platform.isLinux)) return null;
  var dir = p.absolute(path);
  while (!Directory(dir).existsSync() && p.dirname(dir) != dir) {
    dir = p.dirname(dir);
  }
  try {
    final r = Process.runSync('df', ['-Pk', dir]);
    if (r.exitCode != 0) return null;
    final lines = (r.stdout as String).trim().split('\n');
    final fields = lines.last.split(RegExp(r'\s+'));
    final kb = fields.length > 3 ? int.tryParse(fields[3]) : null;
    return kb == null ? null : kb * 1024;
  } on ProcessException {
    return null;
  }
}
