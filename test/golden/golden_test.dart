// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

/// Golden tests:
/// - `valid/X.prooflang` must parse cleanly; its AST dump (with spans) must
///   equal `valid/X.ast.txt`.
/// - `invalid/X.prooflang` must produce diagnostics whose text rendering
///   equals `invalid/X.diagnostics.txt`.
///
/// Regenerate after an intended change with
/// `UPDATE_GOLDENS=1 dart test test/golden`, then review the diff.
void main() {
  final update = Platform.environment['UPDATE_GOLDENS'] == '1';

  List<File> sources(String dir) =>
      Directory(dir)
          .listSync()
          .whereType<File>()
          .where((f) => f.path.endsWith('.prooflang'))
          .toList()
        ..sort((a, b) => a.path.compareTo(b.path));

  void compare(File golden, String actual) {
    if (update || !golden.existsSync()) {
      golden.writeAsStringSync(actual);
      if (!update) fail('created missing golden ${golden.path}; review it');
      return;
    }
    expect(actual, golden.readAsStringSync(), reason: golden.path);
  }

  String stem(File f) =>
      f.path.substring(0, f.path.length - '.prooflang'.length);

  group('valid', () {
    for (final f in sources('test/golden/valid')) {
      test(f.path, () {
        final r = parse(SourceFile(f.path, f.readAsStringSync()));
        expect(
          r.diagnostics,
          isEmpty,
          reason: const TextDiagnosticRenderer().renderAll(r.diagnostics),
        );
        compare(File('${stem(f)}.ast.txt'), dumpAst(r.module));
      });
    }
  });

  group('invalid', () {
    for (final f in sources('test/golden/invalid')) {
      test(f.path, () {
        final r = parse(SourceFile(f.path, f.readAsStringSync()));
        expect(r.diagnostics, isNotEmpty);
        compare(
          File('${stem(f)}.diagnostics.txt'),
          const TextDiagnosticRenderer().renderAll(r.diagnostics),
        );
      });
    }
  });
}
