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
    final lean = measureLean(File('$dir/Baseline.lean').readAsStringSync());
    final pl = measureProofLang(
      File('$dir/Euclid.prooflang').readAsStringSync(),
      excludeDeclarations: {'NatPrime', 'prime_iff', 'euclid_mathlib'},
    );
    expectMetricsTable(dir, renderTable(lean, pl, 'Euclid.prooflang'));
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
    expect(optimized, startsWith('pl1:cc609a9a'));
    expect(optimized, endsWith('dc0f'));
    expect(
      File('$dir/COMPARISON.md').readAsStringSync(),
      contains('`pl1:cc609a9a…dc0f`'),
    );
  });
}
