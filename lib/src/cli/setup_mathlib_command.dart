// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:io';

import 'package:args/command_runner.dart';

import '../lean/mathlib_setup.dart';
import '../lean/toolchain.dart';
import '../process/lean_launcher.dart';
import 'lean_commands.dart' show hostMathlibLocator, leanLauncherFor;

/// `prooflang setup-mathlib`: sets up the shared Mathlib that `build` and
/// `verify` use (see [MathlibSetup]), by default in this platform's native
/// cache folder, where they find it without configuration.
final class SetupMathlibCommand extends Command<bool> {
  final StringSink out;
  final StringSink err;

  /// The setup to run, writing progress to `out` and failures to `err`;
  /// defaults to this machine's ([hostMathlibSetup]). Tests pass one with
  /// a fake Lake.
  late final MathlibSetup Function(StringSink out, StringSink err) setupFor;

  /// Reads a line of the user's answer for `--interactive` (null at the
  /// end of input); defaults to standard input. Tests pass the answers.
  final String? Function() readLine;

  SetupMathlibCommand(
    this.out,
    this.err, {
    MathlibSetup Function(StringSink, StringSink)? setup,
    String? Function()? readLine,
  }) : readLine = readLine ?? stdin.readLineSync {
    // Called once the command runs, when `--nice` is known.
    setupFor =
        setup ??
        (out, err) =>
            hostMathlibSetup(out, err, launcher: leanLauncherFor(this));
    argParser
      ..addFlag(
        'list',
        negatable: false,
        help:
            'List the folders ProofLang looks in on this platform, numbered, '
            'with their state; install nothing.',
      )
      ..addFlag(
        'interactive',
        abbr: 'i',
        negatable: false,
        help:
            'List the folders and ask where to install (a number, or a '
            'folder of your own).',
      )
      ..addOption(
        'select',
        valueHelp: 'n',
        help:
            'Install into the n-th folder of --list (default: 1, the '
            "platform's native cache folder).",
      )
      ..addOption(
        'dir',
        valueHelp: 'folder',
        help:
            'Install into this folder instead (then point ProofLang at it: '
            'the command says how).',
      )
      ..addFlag(
        'force',
        negatable: false,
        help: 'Set up again even if the folder already holds the Mathlib.',
      )
      ..addFlag(
        'dry-run',
        negatable: false,
        help: 'Say what would be done, and do nothing.',
      );
  }

  @override
  String get name => 'setup-mathlib';

  @override
  String get description =>
      'Install the Mathlib ${LeanToolchain.mathlibRev} that build and verify '
      'use (prebuilt; needs Lean).';

  @override
  String get invocation =>
      'prooflang setup-mathlib [--list] '
      '[--interactive | --select <n> | --dir <folder>]';

  @override
  Future<bool> run() async {
    final args = argResults!;
    if (args.rest.isNotEmpty) usageException('unexpected ${args.rest.first}');
    final setup = setupFor(out, err);
    final select = args['select'] as String?;
    final dir = args['dir'] as String?;
    final interactive = args['interactive'] as bool;
    if (args['list'] as bool) {
      // Listing installs nothing: an install option with it is a mistake.
      for (final o in ['interactive', 'select', 'dir', 'force', 'dry-run']) {
        if (args.wasParsed(o)) {
          usageException(
            '--list installs nothing: drop --$o, or run without --list',
          );
        }
      }
      setup.list();
      return true;
    }
    if ([select != null, dir != null, interactive].where((x) => x).length > 1) {
      usageException('give one of --interactive, --select and --dir');
    }
    String? folder = dir;
    if (interactive) {
      folder = setup.choose(readLine);
      if (folder == null) {
        err.writeln('prooflang: no folder chosen; nothing installed');
        return false;
      }
    }
    if (select != null) {
      final n = int.tryParse(select);
      folder = n == null ? null : setup.suggested(n);
      if (folder == null) {
        err.writeln(
          'prooflang: --select $select is not one of the folders of '
          '`prooflang setup-mathlib --list`',
        );
        return false;
      }
    }
    return setup.install(
      folder: folder,
      force: args['force'] as bool,
      dryRun: args['dry-run'] as bool,
    );
  }
}

/// The Mathlib setup of this machine: the host locator, the real `lake`,
/// processes with their output passed through, started by [launcher], and `df`
/// for free space.
MathlibSetup hostMathlibSetup(
  StringSink out,
  StringSink err, {
  LeanLauncher launcher = const LeanLauncher(),
}) {
  final locator = hostMathlibLocator();
  return MathlibSetup(
    locator: locator,
    out: out,
    err: err,
    findLake: () => hostLake(
      platform: locator.platform,
      home: locator.home,
      environment: locator.environment,
    ),
    freeBytes: hostFreeBytes,
    run: (exe, args, dir) async {
      final process = await launcher.start(
        exe,
        args,
        workingDirectory: dir,
        mode: ProcessStartMode.inheritStdio,
      );
      return process.exitCode;
    },
  );
}
