// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:convert';
import 'dart:io';

import 'package:path/path.dart' as p;
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:prooflang/src/lean/mathlib_locator.dart';
import 'package:test/test.dart';

/// The automatic Mathlib lookup. The platform, environment and home are
/// injected, so every platform's search order is checked on any machine;
/// candidate workspaces are real temporary folders with a fake manifest.
void main() {
  late Directory tmp;
  setUp(() => tmp = Directory.systemTemp.createTempSync('prooflang_locate_'));
  tearDown(() => tmp.deleteSync(recursive: true));

  String home() => p.join(tmp.path, 'home');

  /// Creates a workspace at [dir] whose manifest pins Mathlib [rev].
  void workspace(String dir, {String rev = 'v4.36.0'}) {
    Directory(p.join(dir, '.lake', 'packages', 'mathlib'))
        .createSync(recursive: true);
    File(p.join(dir, 'lake-manifest.json')).writeAsStringSync(
      jsonEncode({
        'packages': [
          {'name': 'mathlib', 'inputRev': rev},
        ],
      }),
    );
  }

  MathlibLocator locator(
    HostPlatform platform, {
    Map<String, String> env = const {},
  }) => MathlibLocator(
    platform: platform,
    environment: env,
    home: home(),
    exists: (path) => Directory(path).existsSync(),
  );

  String cache(String base) => p.join(base, 'prooflang', 'mathlib-v4.36.0');

  group('search order, platform-native first', () {
    test('macOS: ~/Library/Caches, then \$XDG_CACHE_HOME, then ~/.cache', () {
      expect(
        locator(
          HostPlatform.macos,
          env: {'XDG_CACHE_HOME': '/xdg'},
        ).automaticCandidates(),
        [
          cache(p.join(home(), 'Library', 'Caches')),
          cache('/xdg'),
          cache(p.join(home(), '.cache')),
        ],
      );
    });

    test('Linux: \$XDG_CACHE_HOME, then ~/.cache; XDG only when set', () {
      expect(
        locator(
          HostPlatform.linux,
          env: {'XDG_CACHE_HOME': '/xdg'},
        ).automaticCandidates(),
        [cache('/xdg'), cache(p.join(home(), '.cache'))],
      );
      expect(locator(HostPlatform.linux).automaticCandidates(), [
        cache(p.join(home(), '.cache')),
      ]);
    });

    test('Windows: %LOCALAPPDATA% only', () {
      expect(
        locator(
          HostPlatform.windows,
          env: {'LOCALAPPDATA': r'C:\Local'},
        ).automaticCandidates(),
        [cache(r'C:\Local')],
      );
    });

    test('a duplicate path is checked once (XDG pointing at ~/.cache)', () {
      expect(
        locator(
          HostPlatform.linux,
          env: {'XDG_CACHE_HOME': p.join(home(), '.cache')},
        ).automaticCandidates(),
        hasLength(1),
      );
    });

    test('the folder name follows the Mathlib pin', () {
      expect(mathlibCacheFolderName, 'mathlib-v4.36.0');
    });
  });

  group('locate', () {
    test('explicit settings win, in order: flag, environment, config', () {
      final l = locator(
        HostPlatform.macos,
        env: {leanPackagesEnv: '/from/env'},
      );
      expect(
        l.locate(flag: '/from/flag', configured: 'cfg').source,
        MathlibSource.flag,
      );
      final fromEnv = l.locate(configured: 'cfg');
      expect(fromEnv.source, MathlibSource.environment);
      expect(fromEnv.packagesDir, '/from/env');
      final fromConfig = locator(HostPlatform.macos)
          .locate(configured: 'deps/.lake/packages', projectRoot: '/proj');
      expect(fromConfig.source, MathlibSource.projectConfig);
      expect(fromConfig.packagesDir, '/proj/deps/.lake/packages');
    });

    test('finds the first valid automatic workspace', () {
      final mac = cache(p.join(home(), 'Library', 'Caches'));
      workspace(mac);
      workspace(cache(p.join(home(), '.cache')));
      final found = locator(HostPlatform.macos).locate();
      expect(found.source, MathlibSource.automatic);
      expect(found.packagesDir, p.join(mac, '.lake', 'packages'));
      expect(found.workspace, mac);
      expect(found.skipped, isEmpty);
    });

    test('a wrong version is skipped with a note, and the search goes on', () {
      final stale = cache(p.join(home(), 'Library', 'Caches'));
      final good = cache(p.join(home(), '.cache'));
      workspace(stale, rev: 'v4.30.0');
      workspace(good);
      final found = locator(HostPlatform.macos).locate();
      expect(found.workspace, good);
      expect(found.skipped.single, contains('v4.30.0'));
      expect(found.skipped.single, startsWith(stale));
    });

    test('nothing found: an error listing every folder checked', () {
      workspace(cache(p.join(home(), '.cache')), rev: 'v4.30.0');
      expect(
        () => locator(HostPlatform.macos).locate(),
        throwsA(
          isA<LeanSetupError>().having(
            (e) => e.message,
            'message',
            allOf(
              contains('no Mathlib v4.36.0 found'),
              contains(cache(p.join(home(), 'Library', 'Caches'))),
              contains(cache(p.join(home(), '.cache'))),
              contains('Skipped (unusable)'),
              contains('--lean-packages'),
              // How to set one up, with the command.
              contains('prooflang setup-mathlib'),
            ),
          ),
        ),
      );
    });
  });

  group('mathlibWorkspaceProblem', () {
    test('accepts the pinned revision; explains anything else', () {
      final good = p.join(tmp.path, 'good');
      workspace(good);
      expect(
        mathlibWorkspaceProblem(p.join(good, '.lake', 'packages')),
        isNull,
      );

      final old = p.join(tmp.path, 'old');
      workspace(old, rev: 'v4.30.0');
      expect(
        mathlibWorkspaceProblem(p.join(old, '.lake', 'packages')),
        contains('pinned to v4.36.0'),
      );

      expect(
        mathlibWorkspaceProblem(p.join(tmp.path, 'none', '.lake', 'packages')),
        contains('no Mathlib workspace'),
      );

      final broken = p.join(tmp.path, 'broken');
      workspace(broken);
      File(p.join(broken, 'lake-manifest.json')).writeAsStringSync('{oops');
      expect(
        mathlibWorkspaceProblem(p.join(broken, '.lake', 'packages')),
        contains('not valid JSON'),
      );
    });
  });
}
