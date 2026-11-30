// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:path/path.dart' as p;
import 'package:prooflang/src/cli/cli.dart';
import 'package:test/test.dart';

/// Golden tests of why a proof failed (since 0.37.0): each
/// `test/golden/explain/X.prooflang` is built natively with `--explain`, and
/// the failures it reports (the failing claim or closing step, its goal and
/// context, what was tried) must equal `X.explain.txt`.
///
/// Regenerate after an intended change with
/// `UPDATE_GOLDENS=1 dart test test/native/native_explain_golden_test.dart`,
/// then review the diff.
void main() {
  final update = Platform.environment['UPDATE_GOLDENS'] == '1';
  final sources =
      Directory('test/golden/explain')
          .listSync()
          .whereType<File>()
          .where((f) => f.path.endsWith('.prooflang'))
          .toList()
        ..sort((a, b) => a.path.compareTo(b.path));

  for (final source in sources) {
    test(p.basenameWithoutExtension(source.path), () async {
      final tmp = Directory.systemTemp.createTempSync('prooflang_explain_');
      addTearDown(() => tmp.deleteSync(recursive: true));
      source.copySync(p.join(tmp.path, p.basename(source.path)));
      final out = StringBuffer(), err = StringBuffer();
      await runCli(
        ['build', tmp.path, '--native', '--explain'],
        out: out,
        err: err,
      );
      // The failures: each `✗` line and the indented lines under it.
      final failures = <String>[];
      var inFailure = false;
      for (final line in '$out'.split('\n')) {
        if (line.startsWith('✗')) {
          inFailure = true;
          failures.add(line);
        } else if (inFailure && line.startsWith('  ')) {
          failures.add(line);
        } else {
          inFailure = false;
        }
      }
      final actual = '${failures.join('\n')}\n';
      final golden = File(source.path.replaceAll('.prooflang', '.explain.txt'));
      if (update || !golden.existsSync()) {
        golden.writeAsStringSync(actual);
        if (!update) fail('created missing golden ${golden.path}; review it');
        return;
      }
      expect(actual, golden.readAsStringSync(), reason: '$out$err');
    }, timeout: const Timeout(Duration(minutes: 3)));
  }
}
