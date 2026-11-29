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

  /// Failures (defaults to [out]).
  final StringSink err;

  MathlibSetup({
    required this.locator,
    required this.run,
    required this.findLake,
    required this.freeBytes,
    required this.out,
    StringSink? err,
  }) : err = err ?? out;

  /// [folder] with a leading `~` expanded to the home directory: a folder
  /// typed at the `--interactive` prompt reaches no shell that would do it
  /// (`~/mathlib` would otherwise become `<cwd>/~/mathlib`). For [install].
  String _expandHome(String folder) {
    final home = locator.home;
    if (home == null || !(folder == '~' || folder.startsWith('~/'))) {
      return folder;
    }
    return p.join(home, folder.substring(folder == '~' ? 1 : 2));
  }

  /// Whether [install] may write into [folder]: it is absent or empty, or
  /// it is a ProofLang Mathlib workspace (its `lakefile.toml` is ours).
  /// Anything else may be the user's own Lean project, whose lakefile and
  /// toolchain the setup would replace.
  static bool _mayWriteInto(String folder) {
    final dir = Directory(folder);
    if (!dir.existsSync() || dir.listSync().isEmpty) return true;
    final lakefile = File(p.join(folder, 'lakefile.toml'));
    return lakefile.existsSync() &&
        lakefile.readAsStringSync().contains('name = "prooflang_mathlib"');
  }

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
      out.writeln(
        'No folder $n; choose 1 to ${folders.length} (for a folder named '
        '$n, type ./$n).',
      );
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

  /// Sets up the pinned Mathlib in [folder] (default: [defaultFolder]; a
  /// leading `~` is the home directory): true when it is ready afterwards.
  ///
  /// A folder already holding it is left as it is, unless [force]. A folder
  /// holding anything else than a ProofLang workspace (the user's own Lean
  /// project, say) is refused unless [force]: its lakefile and toolchain
  /// would be replaced. With [dryRun], only says what it would do (and
  /// fails, as a real run would, when Lean is missing).
  Future<bool> install({
    String? folder,
    bool force = false,
    bool dryRun = false,
  }) async {
    final target = folder == null
        ? defaultFolder
        : p.normalize(p.absolute(_expandHome(folder)));
    if (target == null) {
      err.writeln(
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
    if (!force && !_mayWriteInto(target)) {
      err.writeln(
        'prooflang: $target holds other files, and is not a ProofLang '
        'Mathlib workspace; setting it up would replace its lakefile.toml '
        'and lean-toolchain. Choose a new or empty folder, or pass --force '
        'to set it up there anyway.',
      );
      return false;
    }
    if (status is MathlibUnusable) {
      out.writeln(
        'note: $target is not usable yet (${status.problem}); '
        'setting it up there.',
      );
    }
    final lake = findLake();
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
        out.writeln('  run ${[lake ?? 'lake', ...s].join(' ')}');
      }
    }
    if (lake == null) {
      err.writeln(
        'prooflang: Lean is not installed (no `lake` found). Install it with '
        'elan, then run this again:\n  ${_installLeanHint()}\n'
        '(see https://lean-lang.org/install)',
      );
      return false;
    }
    if (dryRun) return true;
    out.writeln(
      'Setting up Mathlib ${LeanToolchain.mathlibRev} at $target '
      '(downloads ~3 GB of prebuilt files; nothing is compiled).',
    );
    try {
      Directory(target).createSync(recursive: true);
      for (final MapEntry(:key, :value) in mathlibWorkspaceFiles().entries) {
        File(p.join(target, key)).writeAsStringSync(value);
      }
      for (final s in steps) {
        out.writeln('\$ ${[p.basename(lake), ...s].join(' ')}');
        final code = await run(lake, s, target);
        if (code != 0) {
          err.writeln(
            'prooflang: `lake ${s.join(' ')}` failed (exit $code); fix the '
            'cause above and run this again (what was downloaded is kept).',
          );
          return false;
        }
      }
    } on FileSystemException catch (e) {
      err.writeln(
        'prooflang: cannot set up $target: ${e.message}'
        '${e.osError == null ? '' : ' (${e.osError!.message})'}',
      );
      return false;
    } on ProcessException catch (e) {
      err.writeln('prooflang: cannot run $lake: ${e.message}');
      return false;
    }
    final after = mathlibStatus(target);
    if (after is MathlibUnusable) {
      err.writeln(
        'prooflang: the set-up Mathlib is not usable: '
        '${after.problem}',
      );
      return false;
    }
    out.writeln('Mathlib ${LeanToolchain.mathlibRev} is ready at $target.');
    _howToUse(target);
    return true;
  }

  /// Says whether `build` and `verify` will use [folder], decided as they
  /// decide it ([MathlibLocator.locate]): `$PROOFLANG_LEAN_PACKAGES`, or an
  /// earlier folder holding the pinned Mathlib, takes precedence over it.
  /// Otherwise, how to point them at it. Used by [install] after a setup,
  /// and when the folder was already set up.
  void _howToUse(String folder) {
    MathlibLocation? used;
    try {
      used = locator.locate();
    } on LeanSetupError {
      used = null;
    }
    if (used != null && p.equals(used.workspace, folder)) {
      out.writeln('`prooflang build` and `verify` find it automatically.');
      return;
    }
    if (used != null) {
      // An explicit setting names a packages directory, not necessarily
      // inside a workspace: say what it names. A folder found
      // automatically is a workspace, whose prebuilt files can be checked.
      final automatic = used.source == MathlibSource.automatic;
      out.writeln(
        'note: `prooflang build` and `verify` will use the Mathlib at '
        '${automatic ? used.workspace : used.packagesDir} instead '
        '(${used.source.description}).',
      );
      if (automatic) {
        if (mathlibStatus(used.workspace) case MathlibUnusable(
          :final problem,
        )) {
          out.writeln('  It is not ready: $problem.');
        }
      }
    }
    final packages = p.join(folder, '.lake', 'packages');
    out.writeln(
      'To use this one, point ProofLang at it with one of:\n'
      '  --lean-packages $packages\n'
      '  ${_setEnvHint(packages)}\n'
      '  prooflang.toml: [lean] packages = "$packages"',
    );
  }

  /// How to install Lean (elan) on this platform: for [install]'s message
  /// when no `lake` is found.
  String _installLeanHint() => switch (locator.platform) {
    HostPlatform.windows =>
      'curl -O --location https://elan.lean-lang.org/elan-init.ps1; '
          'powershell -ExecutionPolicy Bypass -f elan-init.ps1',
    _ => 'curl https://elan.lean-lang.org/elan-init.sh -sSf | sh',
  };

  /// How to set [leanPackagesEnv] to [packages] in this platform's shell:
  /// one of [_howToUse]'s ways to point ProofLang at a folder.
  String _setEnvHint(String packages) => switch (locator.platform) {
    HostPlatform.windows => 'setx $leanPackagesEnv "$packages"',
    _ => 'export $leanPackagesEnv="$packages"',
  };

  /// [bytes] in GB, one decimal: for [install]'s free-space warning.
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
