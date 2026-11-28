// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:path/path.dart' as p;
import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/lean/lean_codegen.dart';
import 'package:prooflang/src/proof/proof_planner.dart';
import 'package:prooflang/src/semantics/compilation.dart';
import 'package:test/test.dart';

/// Generates Lean for the benchmark and compares it byte for byte with
/// `test/golden/lean/<module>.lean` (deterministic generation,
/// `doc/lean_backend.md` §2.2). Regenerate with UPDATE_GOLDENS=1 and review:
/// these files are exactly what the Lean kernel will check.
void main() {
  final update = Platform.environment['UPDATE_GOLDENS'] == '1';

  List<LeanModuleOutput> generate(String dir) {
    final files =
        Directory(dir)
            .listSync(recursive: true)
            .whereType<File>()
            .where((f) => f.path.endsWith('.prooflang'))
            .map((f) => p.normalize(f.path))
            .toList()
          ..sort();
    final (:root, :config) = findProject(dir);
    final c = Compilation.run(
      const FileSourceProvider(),
      root: root,
      config: config,
      entryPaths: files,
    );
    // Runs while tests are being declared, where `expect` is not allowed.
    if (c.hasErrors) throw StateError('$dir does not compile');
    final env = c.environment;
    final codegen = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    );
    return [
      for (final m in c.elaboration.modules)
        codegen.generate(m, sourcePath: c.graph[m.name]!.parsed.file.uri),
    ];
  }

  for (final dir in ['example/benchmark', 'example/prooflang_project']) {
    group(dir, () {
      final outputs = generate(dir);
      for (final out in outputs) {
        test(out.leanModule, () {
          final golden = File('test/golden/lean/${out.proofLangModule}.lean');
          if (update || !golden.existsSync()) {
            golden
              ..createSync(recursive: true)
              ..writeAsStringSync(out.text);
            if (!update) fail('created ${golden.path}; review it');
            return;
          }
          expect(out.text, golden.readAsStringSync());
        });
      }

      test('generation is deterministic', () {
        final again = generate(dir);
        expect(
          [for (final o in again) o.text],
          [for (final o in outputs) o.text],
        );
      });

      test('every obligation is audited exactly once', () {
        for (final o in outputs) {
          final names = [for (final a in o.audits) a.leanName];
          expect(names.toSet(), hasLength(names.length));
          for (final n in names) {
            expect(o.text, contains('#print axioms $n\n'));
          }
        }
      });
    });
  }
}
