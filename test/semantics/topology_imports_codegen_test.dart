// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// The topologies the generated Lean imports (since 0.131.0): `nhds` and
/// continuity at a number type need its `TopologicalSpace` instance, which
/// their own modules do not declare. `test/lean/
/// offline_verify_instances_test.dart` checks with Lean that they suffice.
void main() {
  /// The `import` lines of the Lean generated for loose module `M` of
  /// [source], which must compile cleanly.
  Set<String> importsOf(String source) {
    final c = compileOne(source);
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    return {
      for (final line in lean.split('\n'))
        if (line.startsWith('import Mathlib.'))
          line.substring('import '.length).trim(),
    };
  }

  const real = 'Mathlib.Topology.MetricSpace.Pseudo.Defs';
  const complex = 'Mathlib.Analysis.Complex.Basic';
  const rational = 'Mathlib.Topology.Instances.Rat';
  const discrete = 'Mathlib.Topology.Order';
  const pairs = 'Mathlib.Topology.Constructions.SumProd';

  test('the limit\'s number type, and no other', () {
    for (final (type, module) in [
      ('ℕ', discrete),
      ('ℤ', discrete),
      ('ℚ', rational),
      ('ℝ', real),
      ('ℂ', complex),
    ]) {
      final imports = importsOf(
        'theorem t(f: $type → $type, L: $type): '
        'Tendsto(f, nhds(L), nhds(L))\n',
      );
      expect(imports.intersection({real, complex, rational, discrete}), {
        module,
      }, reason: type);
    }
  });

  test('those of pairs and functions', () {
    expect(
      importsOf('theorem t(f: ℝ × ℝ → ℕ → ℝ): Continuous(f)\n'),
      containsAll([real, discrete, pairs, 'Mathlib.Topology.Constructions']),
    );
  });

  test('that of a type whose topology an extern takes', () {
    // No `nhds` or `Continuous` in sight: `IsOpen`'s own parameter is what
    // Lean searches at ℝ.
    expect(
      importsOf(
        'extern IsOpen({X: Type(u)}, i: TopologicalSpace(X), s: Set(X)) → Prop '
        '= IsOpen from Mathlib.Topology.Defs.Basic\n\n'
        'theorem t(s: Set(ℝ), h: IsOpen(s)): IsOpen(s)\n',
      ),
      contains(real),
    );
  });

  test('none without a topological notion', () {
    // `Tendsto` between `atTop`s is about filters alone, and a large import
    // would only slow the module down.
    for (final source in [
      'theorem t(x ∈ ℝ): x ≤ x\n',
      'theorem t(f: ℕ → ℕ): Tendsto(f, atTop, atTop)\n',
    ]) {
      expect(
        importsOf(source).where((m) => m.startsWith('Mathlib.Topology')),
        isEmpty,
        reason: source,
      );
    }
  });
}
