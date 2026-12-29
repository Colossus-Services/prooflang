// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:io';

import 'package:path/path.dart' as p;

/// Starts `lean` and `lake`: every process of ProofLang's that runs Lean goes
/// through here (since 0.150.0), so that how they run is decided once.
///
/// With [nice] (the command line's `--nice`) they run at a lower CPU priority,
/// which the processes they start inherit (the `lean`s of `lake build`):
/// through POSIX `nice`, a program of macOS and Linux. It *becomes* the command
/// (`exec`), so the process id, the exit code and a kill on timeout stay the
/// command's. Where there is no `nice` (Windows), they run as without it: the
/// priority changes how long Lean takes, never what it answers.
final class LeanLauncher {
  final bool nice;

  /// Where programs are looked for: this process's variables, or a test's.
  final Map<String, String>? environment;

  const LeanLauncher({this.nice = false, this.environment});

  /// What [nice] adds to the niceness (0 to 19 or 20, the higher the lower the
  /// priority): `nice`'s own default, stated since shells' built-in ones
  /// differ.
  static const niceIncrement = 10;

  /// The path of `nice`, or null where this machine has none.
  String? get _nicePath => Platform.isWindows
      ? null
      : findProgram('nice', environment ?? Platform.environment);

  /// Whether this machine can lower the priority, for the command line's
  /// warning.
  bool get canLowerPriority => _nicePath != null;

  /// [executable] with [arguments] as they are really started. A program that
  /// is not found is started without `nice`, which would report it by an exit
  /// code: callers tell a missing Lean by the [ProcessException].
  (String, List<String>) commandFor(String executable, List<String> arguments) {
    final nicePath = nice ? _nicePath : null;
    if (nicePath == null ||
        findProgram(executable, environment ?? Platform.environment) == null) {
      return (executable, arguments);
    }
    return (nicePath, ['-n', '$niceIncrement', executable, ...arguments]);
  }

  /// [Process.run] of [commandFor].
  Future<ProcessResult> run(
    String executable,
    List<String> arguments, {
    String? workingDirectory,
    Map<String, String>? environment,
  }) {
    final (program, all) = commandFor(executable, arguments);
    return Process.run(
      program,
      all,
      workingDirectory: workingDirectory,
      environment: environment,
    );
  }

  /// [Process.start] of [commandFor].
  Future<Process> start(
    String executable,
    List<String> arguments, {
    String? workingDirectory,
    Map<String, String>? environment,
    ProcessStartMode mode = ProcessStartMode.normal,
  }) {
    final (program, all) = commandFor(executable, arguments);
    return Process.start(
      program,
      all,
      workingDirectory: workingDirectory,
      environment: environment,
      mode: mode,
    );
  }
}

/// The file [program] runs: itself when it is a path, else the first of that
/// name in the folders of [environment]'s `PATH`; null when there is none.
/// Windows' own rules (`;`, `.exe` left out) with [windows].
String? findProgram(
  String program,
  Map<String, String> environment, {
  bool windows = false,
}) {
  if (p.basename(program) != program) {
    return File(program).existsSync() ? program : null;
  }
  final file = windows ? '$program.exe' : program;
  for (final dir in (environment['PATH'] ?? '').split(windows ? ';' : ':')) {
    if (dir.isEmpty) continue;
    final candidate = p.join(dir, file);
    if (File(candidate).existsSync()) return candidate;
  }
  return null;
}
