// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:test/test.dart';

/// How long a round trip may take without telling how long it took. For
/// [roundTripSuite].
const _slow = Duration(minutes: 5);

/// The Lean → ProofLang → Lean round trip (`doc/lean_backend.md` §6) of each
/// of [modules], whole Mathlib modules by name: every theorem and definition
/// `import-lean --all` can express is imported (its printed ProofLang
/// self-checked against Lean's terms), and then `verify` compiles the
/// ProofLang back to Lean, where each statement must be the original's — the
/// proofs cite the originals, so the kernel confirms it.
///
/// The counts are pinned (Mathlib is pinned too): a change means the
/// importer gained or lost coverage, which a reviewer should see.
///
/// Called by each `import_roundtrip*_test.dart` with its own modules (since
/// 0.128.0; one file before). `dart test` runs the tests of one file in
/// order but files in parallel, so splitting the suite is what lets CI use
/// all its cores on it.
///
/// A module may take 30 minutes (15 before 0.155.0): on CI, where four run at
/// once, the slowest take more than 15, which take under 3 alone on a faster
/// machine. One that takes over [_slow] prints how long its import and Lean's
/// check took, so that CI's log tells which are near the limit.
void roundTripSuite(Map<String, ({int theorems, int definitions})> modules) {
  String? skip;
  try {
    hostMathlibLocator().locate();
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  Future<(int, String)> run(List<String> args) async {
    final out = StringBuffer();
    final err = StringBuffer();
    final code = await runCli(args, out: out, err: err);
    return (code, '$out$err');
  }

  group('round trip', skip: skip, () {
    modules.forEach((module, expected) {
      test(module, () async {
        final tmp = Directory.systemTemp.createTempSync('prooflang_rt_');
        addTearDown(() => tmp.deleteSync(recursive: true));
        final file = '${tmp.path}/Imported.prooflang';
        final watch = Stopwatch()..start();
        final (importCode, importOut) = await run([
          'import-lean',
          module,
          '--all',
          '-o',
          file,
        ]);
        final imported = watch.elapsed;
        expect(importCode, 0, reason: importOut);
        expect(
          importOut,
          contains(
            'Imported ${expected.theorems} theorem(s), '
            '${expected.definitions} definition(s)',
          ),
        );
        expect(importOut, contains('(self-check: meanings match)'));
        // Lean's generated declarations are skipped, not reported as not
        // imported (since 0.73.0 `noConfusion`, since 0.76.0 the derived
        // eliminators `casesOn`, `recOn`, `below`, `brecOn`).
        expect(
          importOut,
          isNot(
            matches(
              RegExp(
                r'not imported: \S+\.(casesOn|recOn|brecOn|binductionOn|'
                r'below|ibelow|noConfusion|noConfusionType|ctorIdx):',
              ),
            ),
          ),
        );

        final (verifyCode, verifyOut) = await run(['verify', tmp.path]);
        expect(verifyCode, 0, reason: verifyOut);
        // The summary has no plural for a module with one theorem.
        final obligations = expected.theorems == 1
            ? '1 obligation'
            : '${expected.theorems} obligations';
        expect(
          verifyOut,
          contains(
            '$obligations: ${expected.theorems} verified, 0 failed, 0 open',
          ),
        );
        if (watch.elapsed > _slow) {
          print(
            '$module: imported in ${imported.inSeconds} s, checked by Lean in '
            '${(watch.elapsed - imported).inSeconds} s',
          );
        }
      }, timeout: const Timeout(Duration(minutes: 30)));
    });
  });
}
