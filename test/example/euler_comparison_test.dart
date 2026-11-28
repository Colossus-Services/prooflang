// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'comparison_metrics.dart';

/// Measures the Euler example (example/lean_to_prooflang/euler/) and pins
/// the numbers in COMPARISON.md (rules: comparison_metrics.dart).
void main() {
  const dir = 'example/lean_to_prooflang/euler';

  test('COMPARISON.md contains the measured table', () {
    final lean = measureLean(File('$dir/Baseline.lean').readAsStringSync());
    final pl = measureProofLang(
      File('$dir/Euler.prooflang').readAsStringSync(),
    );
    expectMetricsTable(dir, renderTable(lean, pl, 'Euler.prooflang'));
  });

  test('the three modules elaborate together without errors', () {
    final files = ['Euler', 'Bridge', 'Imported'];
    final c = Compilation.run(
      MemorySourceProvider({
        for (final f in files)
          '$dir/$f.prooflang': File('$dir/$f.prooflang').readAsStringSync(),
      }),
      root: dir,
      config: null,
      entryPaths: [for (final f in files) '$dir/$f.prooflang'],
    );
    expect(c.hasErrors, isFalse);
  });

  test('the elementary module never imports the group-theoretic proof', () {
    final c = Compilation.run(
      MemorySourceProvider({
        '$dir/Euler.prooflang': File('$dir/Euler.prooflang').readAsStringSync(),
      }),
      root: dir,
      config: null,
      entryPaths: ['$dir/Euler.prooflang'],
    );
    final euler = c.elaboration.modules.singleWhere((m) => m.name == 'Euler');
    expect(
      euler.leanImports,
      isNot(contains('Mathlib.FieldTheory.Finite.Basic')),
    );
  });
}
