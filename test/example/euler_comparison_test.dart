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
    final source = File('$dir/Euler.prooflang').readAsStringSync();
    final automatedSource = File('$dir/EulerAutomated.prooflang')
        .readAsStringSync();
    expectMetricsTable(
      dir,
      renderTable(
        lean,
        measureProofLang(source),
        'Euler.prooflang',
        automated: measureProofLang(automatedSource),
        automatedFile: 'EulerAutomated.prooflang',
        steps: [proofSteps(source), proofSteps(automatedSource)],
      ),
    );
  });

  test('the automated proof states the same theorems', () {
    final c = Compilation.run(
      MemorySourceProvider({
        for (final f in ['Euler', 'EulerAutomated'])
          '$dir/$f.prooflang': File('$dir/$f.prooflang').readAsStringSync(),
      }),
      root: dir,
      config: null,
      entryPaths: ['$dir/Euler.prooflang', '$dir/EulerAutomated.prooflang'],
    );
    expect(c.hasErrors, isFalse);
    String hashOf(String module, String name) => c.elaboration.modules
        .singleWhere((m) => m.name == module)
        .hashes[ConstRef(module, name)]!;
    for (final t in [
      'mul_mod_mem',
      'mul_mod_injective',
      'image_mul_mod',
      'prod_mul_mod',
      'prod_coprime',
      'euler',
      'totient_prime',
      'fermat',
    ]) {
      expect(hashOf('EulerAutomated', t), hashOf('Euler', t), reason: t);
    }
  });

  test('the four modules elaborate together without errors', () {
    final files = ['Euler', 'EulerAutomated', 'Bridge', 'Imported'];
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
