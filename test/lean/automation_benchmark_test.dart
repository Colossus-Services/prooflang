// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
library;

import 'dart:convert';
import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:test/test.dart';

/// The automation benchmark (`example/automation/README.md`): per strategy,
/// the exact set of obligations it closes, built from scratch so every
/// search really runs (no stored scripts).
void main() {
  String? packages;
  String? skip;
  try {
    packages = hostMathlibLocator().locate().packagesDir;
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  /// Module → the obligations its strategy does *not* close. Everything
  /// else in the module must be verified. Changing a pin is deliberate:
  /// update the README table with it.
  const open = <String, Set<String>>{
    'Automatic': {'six_dvd_three_consecutive', 'le_of_dvd_pos'},
    'Induction': {'pow2_ge_square'},
    'Simplify': {'two_dvd_consecutive'},
    'Search': {'pow2_ge_square_search'},
  };

  test(
    'each strategy closes exactly its pinned obligations',
    () async {
      // A fresh copy: no generated project, so no stored search scripts.
      final tmp = Directory.systemTemp.createTempSync('prooflang_auto_');
      addTearDown(() => tmp.deleteSync(recursive: true));
      for (final f in Directory('example/automation').listSync()) {
        if (f is File && f.path.endsWith('.prooflang')) {
          f.copySync('${tmp.path}/${f.uri.pathSegments.last}');
        }
      }

      final out = StringBuffer();
      await runCli(
        ['build', tmp.path, '--format', 'json', '--lean-packages', packages!],
        out: out,
        err: StringBuffer(),
      );
      final text = out.toString();
      final json =
          jsonDecode(text.substring(text.lastIndexOf('{\n  "version"'))) as Map;
      // `Automation.<Module>.<theorem>` → status.
      final status = {
        for (final r in (json['records'] as List).cast<Map<String, Object?>>())
          r['declaration'] as String: r['status'] as String,
      };

      final readme = File('example/automation/README.md').readAsStringSync();
      for (final MapEntry(key: module, value: expectedOpen) in open.entries) {
        final prefix = 'Automation.$module.';
        final mine = {
          for (final MapEntry(:key, :value) in status.entries)
            if (key.startsWith(prefix)) key.substring(prefix.length): value,
        };
        expect(mine, isNotEmpty, reason: module);
        final notVerified = {
          for (final MapEntry(:key, :value) in mine.entries)
            if (value != 'verified') key,
        };
        expect(notVerified, expectedOpen, reason: 'open in $module');

        // The README row says the same.
        final closed = mine.length - expectedOpen.length;
        final rate = (100 * closed / mine.length).round();
        expect(
          readme,
          contains('`$module.prooflang` | $closed | ${mine.length} | $rate% |'),
          reason: 'README row for $module',
        );
      }
    },
    skip: skip,
    timeout: const Timeout(Duration(minutes: 20)),
  );
}
