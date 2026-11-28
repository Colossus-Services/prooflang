// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// `let x := value: body`, and pair projections `p.1` / `p.2`.
void main() {
  test('round-trip through the canonical printer', () {
    for (final src in [
      'definition f(n ∈ ℕ) → ℕ: let m := n * n: m + m\n',
      'definition f(n ∈ ℕ) → ℤ: let m: ℤ := n: m - 1\n',
      'theorem t(p: ℕ × ℕ): p.1 + p.2 = p.2 + p.1\n',
    ]) {
      final r = parseString(src);
      expect(r.diagnostics, isEmpty, reason: src);
      final printed = const AstPrinter().printModule(r.module);
      expect(printed, src);
      expect(parseString(printed).module, r.module);
    }
  });

  test('a let means its inlined body (same hash)', () {
    expect(
      hashOf('definition f(n ∈ ℕ) → ℕ: let m := n * n: m + m', 'f'),
      hashOf('definition f(n ∈ ℕ) → ℕ: n * n + n * n', 'f'),
    );
  });

  test('a typed let coerces its value, and checks it', () {
    expectClean(compileOne('definition f(n ∈ ℕ) → ℤ: let m: ℤ := n: m - 1\n'));
    final c = compileOne('definition f(n ∈ ℕ) → ℕ: let m: ℕ := {1}: m\n');
    expect(c.hasErrors, isTrue);
  });

  test('`let` stays usable as an ordinary name', () {
    expectClean(compileOne('definition let(n ∈ ℕ) → ℕ: n\n'));
  });

  test('p.1 and p.2 are the pair\'s components', () {
    final c = compileOne('theorem t(p: ℕ × ℤ): p.2 = p.2 ∧ p.1 = p.1\n');
    expectClean(c);
    expect(
      hashOf('theorem t(p: ℕ × ℕ): p.1 = p.1', 't'),
      isNot(hashOf('theorem t(p: ℕ × ℕ): p.2 = p.2', 't')),
    );
  });

  test('p.1.2 nests, as (p.1).2', () {
    expect(
      hashOf('theorem t(p: (ℕ × ℤ) × ℕ): p.1.2 = 0', 't'),
      hashOf('theorem t(p: (ℕ × ℤ) × ℕ): (p.1).2 = 0', 't'),
    );
  });

  test('p.3 of a pair is an error', () {
    final c = compileOne('theorem t(p: ℕ × ℕ): p.3 = p.3\n');
    expect(errorCodes(c), contains(TypeCodes.noSuchField.id));
  });

  test('the generated Lean has Prod.fst / Prod.snd and no let', () {
    final c = compileOne(
      'theorem t(p: ℕ × ℕ): let s := p.1 + p.2: s = p.2 + p.1\n',
    );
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
      contains('(Prod.fst p + Prod.snd p) = (Prod.snd p + Prod.fst p)'),
    );
  });
}
