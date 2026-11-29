// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:args/command_runner.dart';
import 'package:path/path.dart' as p;
import 'package:prooflang/src/cli/setup_mathlib_command.dart';
import 'package:prooflang/src/lean/mathlib_locator.dart';
import 'package:prooflang/src/lean/mathlib_setup.dart';
import 'package:prooflang/src/lean/toolchain.dart';
import 'package:test/test.dart';

/// `prooflang setup-mathlib` without Lean: a fake `lake` whose `cache get`
/// writes what the real one leaves behind, on every platform's folders.
void main() {
  late Directory home;
  setUp(() => home = Directory.systemTemp.createTempSync('prooflang_home_'));
  tearDown(() => home.deleteSync(recursive: true));

  /// A locator for [platform], with [home] as the home directory (and
  /// Windows' `%LOCALAPPDATA%` under it).
  MathlibLocator locator(
    HostPlatform platform, {
    Map<String, String> environment = const {},
  }) => MathlibLocator(
    platform: platform,
    environment: {
      if (platform == HostPlatform.windows)
        'LOCALAPPDATA': p.join(home.path, 'AppData', 'Local'),
      ...environment,
    },
    home: home.path,
    exists: (path) => Directory(path).existsSync(),
  );

  /// Makes [workspace] what a finished setup leaves: a manifest pinning
  /// [rev], Mathlib's sources and (with [prebuilt]) its `Mathlib.olean`.
  void fakeWorkspace(
    String workspace, {
    String rev = LeanToolchain.mathlibRev,
    bool prebuilt = true,
  }) {
    final lean = Directory(
      p.join(
        workspace,
        '.lake',
        'packages',
        'mathlib',
        '.lake',
        'build',
        'lib',
        'lean',
      ),
    )..createSync(recursive: true);
    File(p.join(workspace, 'lake-manifest.json')).writeAsStringSync(
      jsonEncode({
        'packages': [
          {'name': 'mathlib', 'inputRev': rev},
        ],
      }),
    );
    if (prebuilt) {
      File(p.join(lean.path, 'Mathlib.olean')).writeAsStringSync('');
    }
  }

  /// The Lake commands a setup ran, as `<folder>: <args>`.
  late List<String> ran;

  /// A setup on [platform] whose `lake` (null: not installed) records its
  /// commands, `cache get` leaving a finished workspace; a step listed in
  /// [failing] exits 1. [free] is the free space reported.
  MathlibSetup setup(
    StringSink out, {
    HostPlatform platform = HostPlatform.linux,
    Map<String, String> environment = const {},
    String? lake = '/usr/bin/lake',
    Set<String> failing = const {},
    int? free,
  }) {
    ran = [];
    return MathlibSetup(
      locator: locator(platform, environment: environment),
      out: out,
      findLake: () => lake,
      freeBytes: (_) => free,
      run: (exe, args, dir) async {
        final step = args.join(' ');
        ran.add('$dir: $step');
        if (failing.contains(step)) return 1;
        if (step == 'exe cache get') fakeWorkspace(dir);
        return 0;
      },
    );
  }

  String folder(List<String> parts) =>
      p.joinAll([home.path, ...parts, 'prooflang', mathlibCacheFolderName]);

  test('the workspace files carry the toolchain pins', () {
    final files = mathlibWorkspaceFiles();
    expect(files['lean-toolchain']!.trim(), LeanToolchain.lean);
    expect(
      files['lakefile.toml'],
      allOf(
        contains('git = "${LeanToolchain.mathlibGit}"'),
        contains('rev = "${LeanToolchain.mathlibRev}"'),
      ),
    );
  });

  group('the default folder is the platform\'s native cache', () {
    for (final (platform, parts, environment) in [
      (HostPlatform.macos, ['Library', 'Caches'], const <String, String>{}),
      (HostPlatform.linux, ['.cache'], const <String, String>{}),
      (HostPlatform.windows, ['AppData', 'Local'], const <String, String>{}),
    ]) {
      test(platform.name, () {
        final s = setup(
          StringBuffer(),
          platform: platform,
          environment: environment,
        );
        expect(s.defaultFolder, folder(parts));
        // Where build and verify look first: set up there, found as is.
        expect(s.defaultFolder, locator(platform).automaticCandidates().first);
      });
    }

    test(r'Linux honours $XDG_CACHE_HOME', () {
      final xdg = p.join(home.path, 'xdg');
      final s = setup(StringBuffer(), environment: {'XDG_CACHE_HOME': xdg});
      expect(s.defaultFolder, p.join(xdg, 'prooflang', mathlibCacheFolderName));
    });

    test('no home: no default, and --dir is asked for', () async {
      final out = StringBuffer();
      final s = MathlibSetup(
        locator: MathlibLocator(
          platform: HostPlatform.linux,
          environment: const {},
          home: null,
          exists: (_) => false,
        ),
        out: out,
        findLake: () => '/usr/bin/lake',
        freeBytes: (_) => null,
        run: (_, _, _) async => 0,
      );
      expect(s.defaultFolder, isNull);
      expect(await s.install(), isFalse);
      expect('$out', contains('--dir'));
    });
  });

  test('--list numbers the folders and gives their state', () {
    final out = StringBuffer();
    final s = setup(out, platform: HostPlatform.macos);
    fakeWorkspace(folder(['Library', 'Caches']));
    fakeWorkspace(folder(['.cache']), rev: 'v4.0.0');
    s.list();
    final text = '$out';
    expect(
      text,
      contains('[1] ${folder(['Library', 'Caches'])} (default): ready'),
    );
    expect(text, contains('[2] ${folder(['.cache'])}: unusable'));
    expect(text, contains('v4.0.0'));
    expect(text, contains('--select <n>'));
  });

  test('--list says an environment setting takes precedence', () {
    final out = StringBuffer();
    setup(out, environment: {leanPackagesEnv: '/elsewhere'}).list();
    expect('$out', contains('$leanPackagesEnv is set (/elsewhere)'));
  });

  test('installs: writes the workspace, then update and cache get', () async {
    final out = StringBuffer();
    final s = setup(out);
    final target = s.defaultFolder!;
    expect(await s.install(), isTrue, reason: '$out');
    expect(ran, ['$target: update', '$target: exe cache get']);
    expect(
      File(p.join(target, 'lakefile.toml')).readAsStringSync(),
      mathlibWorkspaceFiles()['lakefile.toml'],
    );
    expect(mathlibStatus(target), isA<MathlibReady>());
    expect('$out', contains('find it automatically'));
  });

  test('a folder already set up is left as it is (unless --force)', () async {
    final s = setup(StringBuffer());
    fakeWorkspace(s.defaultFolder!);
    expect(await s.install(), isTrue);
    expect(ran, isEmpty);
    expect(await s.install(force: true), isTrue);
    expect(ran, hasLength(2));
  });

  test('a folder without the prebuilt files is set up again', () async {
    final out = StringBuffer();
    final s = setup(out);
    fakeWorkspace(s.defaultFolder!, prebuilt: false);
    expect(mathlibStatus(s.defaultFolder!), isA<MathlibUnusable>());
    expect(await s.install(), isTrue);
    expect(ran, hasLength(2));
    expect('$out', contains('prebuilt files are missing'));
  });

  test('--dry-run writes and runs nothing', () async {
    final out = StringBuffer();
    final s = setup(out);
    expect(await s.install(dryRun: true), isTrue);
    expect(ran, isEmpty);
    expect(Directory(s.defaultFolder!).existsSync(), isFalse);
    expect(
      '$out',
      allOf(contains('write lakefile.toml'), contains('exe cache get')),
    );
  });

  group('without Lean, it says how to install it', () {
    for (final (platform, hint) in [
      (HostPlatform.linux, 'elan-init.sh'),
      (HostPlatform.macos, 'elan-init.sh'),
      (HostPlatform.windows, 'elan-init.ps1'),
    ]) {
      test(platform.name, () async {
        final out = StringBuffer();
        expect(
          await setup(out, platform: platform, lake: null).install(),
          isFalse,
        );
        expect(
          '$out',
          allOf(contains('Lean is not installed'), contains(hint)),
        );
        expect(ran, isEmpty);
      });
    }
  });

  test('a failing Lake step stops the setup and says so', () async {
    final out = StringBuffer();
    expect(await setup(out, failing: {'update'}).install(), isFalse);
    expect(ran, hasLength(1));
    expect('$out', contains('`lake update` failed (exit 1)'));
  });

  test('little free space is warned about', () async {
    final out = StringBuffer();
    await setup(out, free: 2 * 1024 * 1024 * 1024).install(dryRun: true);
    expect('$out', contains('warning: 2.0 GB free'));
  });

  test('a folder ProofLang does not look in: how to point it there', () async {
    for (final (platform, hint) in [
      (HostPlatform.linux, 'export $leanPackagesEnv='),
      (HostPlatform.windows, 'setx $leanPackagesEnv'),
    ]) {
      final out = StringBuffer();
      final dir = p.join(home.path, 'custom-${platform.name}');
      expect(await setup(out, platform: platform).install(folder: dir), isTrue);
      expect(
        '$out',
        allOf(
          contains('not a folder ProofLang looks in'),
          contains('--lean-packages ${p.join(dir, '.lake', 'packages')}'),
          contains(hint),
        ),
      );
    }
  });

  group('the command', () {
    /// Runs `setup-mathlib` [args] with the fake setup, [answers] as what
    /// the user types (then end of input): (result, output).
    Future<(bool?, String)> command(
      List<String> args, {
      List<String> answers = const [],
    }) async {
      final out = StringBuffer(), err = StringBuffer();
      final input = answers.iterator;
      final runner = CommandRunner<bool>('prooflang', '')
        ..addCommand(
          SetupMathlibCommand(
            out,
            err,
            setup: (o) => setup(o, platform: HostPlatform.macos),
            readLine: () => input.moveNext() ? input.current : null,
          ),
        );
      try {
        final r = await runner.run(['setup-mathlib', ...args]);
        return (r, '$out$err');
      } on UsageException catch (e) {
        return (null, e.message);
      }
    }

    test('--select installs into the n-th listed folder', () async {
      final (ok, _) = await command(['--select', '2']);
      expect(ok, isTrue);
      expect(ran.first, startsWith(folder(['.cache'])));
    });

    group('--interactive', () {
      test('lists the folders and installs into the one chosen', () async {
        final (ok, text) = await command(['-i'], answers: ['2']);
        expect(ok, isTrue);
        expect(text, contains('[2] ${folder(['.cache'])}'));
        expect(text, contains('Install into [1-2]'));
        expect(ran.first, startsWith(folder(['.cache'])));
      });

      test('Enter takes the default', () async {
        final (ok, _) = await command(['--interactive'], answers: ['']);
        expect(ok, isTrue);
        expect(ran.first, startsWith(folder(['Library', 'Caches'])));
      });

      test('a typed folder is installed into', () async {
        final dir = p.join(home.path, 'typed');
        final (ok, _) = await command(['-i'], answers: [dir]);
        expect(ok, isTrue);
        expect(ran.first, startsWith(dir));
      });

      test('an unknown number is asked again', () async {
        final (ok, text) = await command(['-i'], answers: ['7', '1']);
        expect(ok, isTrue);
        expect(text, contains('No folder 7'));
        expect(ran.first, startsWith(folder(['Library', 'Caches'])));
      });

      test('no answer installs nothing', () async {
        final (ok, text) = await command(['-i']);
        expect(ok, isFalse);
        expect(text, contains('no folder chosen'));
        expect(ran, isEmpty);
      });
    });

    test('--select out of range is refused', () async {
      final (ok, text) = await command(['--select', '9']);
      expect(ok, isFalse);
      expect(text, contains('not one of the folders'));
      expect(ran, isEmpty);
    });

    test('--dir installs where it says', () async {
      final dir = p.join(home.path, 'mine');
      final (ok, _) = await command(['--dir', dir]);
      expect(ok, isTrue);
      expect(ran.first, startsWith(dir));
    });

    test('two ways of choosing a folder are a usage error', () async {
      for (final args in [
        ['--select', '1', '--dir', '/x'],
        ['-i', '--select', '1'],
        ['-i', '--dir', '/x'],
      ]) {
        final (ok, text) = await command(args);
        expect(ok, isNull, reason: '$args');
        expect(text, contains('give one of'), reason: '$args');
      }
    });

    test('--list installs nothing', () async {
      final (ok, text) = await command(['--list']);
      expect(ok, isTrue);
      expect(text, contains('[1]'));
      expect(ran, isEmpty);
    });
  });
}
