// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// The Analysis prelude (Filter, atTop, nhds, Tendsto) and sequence
/// indexing `a[i]`.
void main() {
  test('a[i] means a(i): same meaning and hash', () {
    expect(
      hashOf('theorem t(a: ℕ → ℝ): a[0] = a[0]', 't'),
      hashOf('theorem t(a: ℕ → ℝ): a(0) = a(0)', 't'),
    );
  });

  test('a[i] checks the index against the sequence\'s domain', () {
    final c = compileOne('theorem t(a: ℕ → ℝ, x ∈ ℝ): a[x] = a[x]\n');
    expect(c.hasErrors, isTrue);
  });

  test('indexing a non-function is an error with a hint', () {
    final c = compileOne('theorem t(x ∈ ℝ): x[0] = x[0]\n');
    expect(errorCodes(c), contains(SemanticCodes.unsupportedConstruct.id));
  });

  test('Tendsto, atTop and nhds elaborate; implicits are inferred', () {
    expectClean(
      compileOne(
        'theorem t(a: ℕ → ℝ, L ∈ ℝ): '
        'Tendsto(a, atTop, nhds(L)) → Tendsto(a, atTop, nhds(L))\n',
      ),
    );
  });

  test('a mismatched filter is an error', () {
    // nhds(L) is a filter on ℝ, but `a` maps into ℕ.
    final c = compileOne(
      'theorem t(a: ℕ → ℕ, L ∈ ℝ): Tendsto(a, atTop, nhds(L))\n',
    );
    expect(c.hasErrors, isTrue);
  });

  test('the generated Lean is Mathlib\'s Filter.Tendsto', () {
    final c = compileOne(
      'theorem t(a: ℕ → ℝ, L ∈ ℝ): Tendsto(a, atTop, nhds(L))\n',
    );
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(lean, contains('Filter.Tendsto a Filter.atTop (nhds L)'));
    expect(lean, contains('import Mathlib.Order.Filter.AtTopBot.Defs'));
    expect(lean, contains('import Mathlib.Topology.Defs.Filter'));
  });
}
