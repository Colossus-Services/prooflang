// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// User coercions: `coercion f`.
void main() {
  const point =
      'structure Point2:\n'
      '    x: ℤ\n'
      '    y: ℤ\n'
      'definition taxicab(p: Point2) → ℤ: |p.x| + |p.y|\n'
      'coercion taxicab\n';

  test('round-trip through the canonical printer', () {
    const src = 'coercion taxicab\n';
    final r = parseString(src);
    expect(r.diagnostics, isEmpty);
    expect(const AstPrinter().printModule(r.module), src);
  });

  test('`coercion` stays usable as an ordinary name', () {
    expectClean(compileOne('definition coercion(n ∈ ℕ) → ℕ: n\n'));
  });

  test('the function is inserted: same meaning as writing it', () {
    expect(
      hashOf('${point}theorem t(p: Point2): (p : ℤ) ≥ 0', 't'),
      hashOf('${point}theorem t(p: Point2): taxicab(p) ≥ 0', 't'),
    );
  });

  test('a coercion into ℤ continues up the number tower', () {
    expectClean(compileOne('${point}theorem t(p: Point2): (p : ℝ) ≥ 0\n'));
  });

  test('it applies to function arguments', () {
    expectClean(
      compileOne(
        '${point}definition double(n ∈ ℤ) → ℤ: 2 * n\n'
        'theorem t(p: Point2): double(p) = double(p)\n',
      ),
    );
  });

  test('without the declaration, the mismatch is an error', () {
    final c = compileOne(
      'structure Point2:\n'
      '    x: ℤ\n'
      'definition f(p: Point2) → ℤ: p.x\n'
      'theorem t(p: Point2): (p : ℤ) ≥ 0\n',
    );
    expect(c.hasErrors, isTrue);
  });

  test('a coercion must be a one-argument function between two types', () {
    final c = compileOne(
      'definition k → ℕ: 3\n'
      'coercion k\n',
    );
    expect(errorCodes(c), contains(SemanticCodes.unsupportedConstruct.id));
  });

  test('importing modules see the coercion', () {
    final c = compileSources({
      'proj/A.prooflang': 'module A\n$point',
      'proj/B.prooflang':
          'module B\nimport A\n'
          'theorem t(p: A.Point2): (p : ℤ) ≥ 0\n',
    });
    expectClean(c);
  });

  test('the generated Lean has a Coe instance', () {
    final c = compileOne(point);
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(
      lean,
      contains('instance coe_taxicab : Coe M.Point2 ℤ := ⟨M.taxicab⟩'),
    );
  });
}
