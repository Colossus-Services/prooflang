// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
library;

import 'package:prooflang/prooflang.dart';
import 'package:prooflang/src/lean/lean_build.dart';
import 'package:prooflang/src/verify/offline_verify.dart';
import 'package:test/test.dart';

import 'offline_fixture.dart';

/// A certified library declaration must be Mathlib's: checked against the
/// library pins (see `offline_fixture.dart`).
void main() {
  final f = OfflineFixture();

  group('offline verification, against the library pins', skip: f.skip, () {
    f.certifiedProject(offlineSource, 5);

    test(
      'a library declaration that is not Mathlib\'s fails its theorem',
      () async {
        // Offline verification with pins that disagree with the certificate's
        // `Real` (as if the certificate had redefined it).
        final tmp = f.tmp;
        final c = Compilation.run(
          MemorySourceProvider({'${tmp.path}/Off.prooflang': offlineSource}),
          root: tmp.path,
          config: null,
          entryPaths: ['${tmp.path}/Off.prooflang'],
        );
        final certDir = '${tmp.path}/generated/certificate';
        final generated = await buildLean(
          modules: c.elaboration.modules,
          sources: {for (final m in c.graph.modules) m.name: m.parsed.file},
          typeOf: (r) => c.environment[r]?.type,
          structureOf: c.environment.structure,
          externOf: c.environment.extern,
          options: LeanBuildOptions(
            outputDir: '${tmp.path}/scratch',
            runLean: false,
            searchScriptsFrom: '$certDir/search.json',
          ),
        );
        final pins = {...loadLibraryPins()!, 'Real': '0' * 32};
        final v = verifyOffline(
          modules: c.elaboration.modules,
          outputs: [
            for (final o in generated.outputs)
              if (o.proofLangModule.isNotEmpty) o,
          ],
          typeOf: (r) => c.environment[r]?.type,
          identity: c.environment.identity,
          dir: certDir,
          libraryPins: pins,
        );
        final squares = v.records.singleWhere(
          (r) => r.declaration.endsWith('.squares'),
        );
        expect(squares.status, VerificationStatus.failed);
        expect(squares.reason, contains("Real is not Mathlib's"));
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );
  });
}
