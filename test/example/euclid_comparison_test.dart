// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'comparison_metrics.dart';

/// Measures the Euclid example (example/lean_to_prooflang/euclid/) and pins
/// the numbers in COMPARISON.md (rules: comparison_metrics.dart).
void main() {
  const dir = 'example/lean_to_prooflang/euclid';

  test('COMPARISON.md contains the measured table', () {
    // The Mathlib bridge has no counterpart in the baseline.
    const bridge = {'NatPrime', 'prime_iff', 'euclid_mathlib'};
    final lean = measureLean(File('$dir/Baseline.lean').readAsStringSync());
    final source = File('$dir/Euclid.prooflang').readAsStringSync();
    final automatedSource = File('$dir/EuclidAutomated.prooflang')
        .readAsStringSync();
    expectMetricsTable(
      dir,
      renderTable(
        lean,
        measureProofLang(source, excludeDeclarations: bridge),
        'Euclid.prooflang',
        automated: measureProofLang(
          automatedSource,
          excludeDeclarations: bridge,
        ),
        automatedFile: 'EuclidAutomated.prooflang',
        steps: [
          proofSteps(source, excludeDeclarations: bridge),
          proofSteps(automatedSource, excludeDeclarations: bridge),
        ],
      ),
    );
  });

  test('the automated proof states the same theorems', () {
    // Each theorem of Euclid.prooflang has the same statement — the same
    // semantic hash — in EuclidAutomated.prooflang, but `factorial` (which
    // the automated version takes from the standard library as `n!`).
    final c = Compilation.run(
      MemorySourceProvider({
        for (final f in ['Euclid', 'EuclidAutomated'])
          '$dir/$f.prooflang': File('$dir/$f.prooflang').readAsStringSync(),
      }),
      root: dir,
      config: null,
      entryPaths: ['$dir/Euclid.prooflang', '$dir/EuclidAutomated.prooflang'],
    );
    expect(c.hasErrors, isFalse);
    String hashOf(String module, String name) => c.elaboration.modules
        .singleWhere((m) => m.name == module)
        .hashes[ConstRef(module, name)]!;
    for (final t in ['prime_iff', 'exists_prime_factor', 'euclid_mathlib']) {
      expect(hashOf('EuclidAutomated', t), hashOf('Euclid', t), reason: t);
    }
  });

  test('the optimized theorem is the imported Mathlib theorem (same hash)', () {
    final c = Compilation.run(
      MemorySourceProvider({
        '$dir/Euclid.prooflang': File('$dir/Euclid.prooflang')
            .readAsStringSync(),
        '$dir/Imported.prooflang': File('$dir/Imported.prooflang')
            .readAsStringSync(),
      }),
      root: dir,
      config: null,
      entryPaths: ['$dir/Euclid.prooflang', '$dir/Imported.prooflang'],
    );
    expect(c.hasErrors, isFalse);
    String hashOf(String module, String name) => c.elaboration.modules
        .singleWhere((m) => m.name == module)
        .hashes[ConstRef(module, name)]!;
    final optimized = hashOf('Euclid', 'euclid_mathlib');
    expect(optimized, hashOf('Imported', 'exists_infinite_primes'));
    // The value COMPARISON.md quotes.
    expect(optimized, startsWith('pl1:1f55b3e1'));
    expect(optimized, endsWith('2231'));
    expect(
      File('$dir/COMPARISON.md').readAsStringSync(),
      contains('`pl1:1f55b3e1…2231`'),
    );
  });
}
