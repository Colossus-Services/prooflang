// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Bounded relation binders: `∀ ε > 0: P`, `∃ p ≥ n: P` (Lean's binder
/// predicates), desugared exactly as Lean unfolds them.
void main() {
  test('round-trip through the canonical printer', () {
    for (final src in [
      'theorem t: ∀ ε > 0: ε = ε\n',
      'theorem t(n ∈ ℕ): ∃ p ≥ n: p = p\n',
      'theorem t: ∀ a, b < 3, c ≠ a: a = a\n',
    ]) {
      final first = parseString(src).module;
      expect(parseString(src).diagnostics, isEmpty);
      final printed = const AstPrinter().printModule(first);
      expect(printed, src);
      expect(parseString(printed).module, first);
    }
  });

  group('same meaning as the spelled-out form', () {
    final pairs = <String, (String, String)>{
      '∀ x > e: P is ∀ x, x > e → P': (
        'theorem t(n ∈ ℕ): ∀ x > n: x ≥ 1',
        'theorem t(n ∈ ℕ): ∀ x ∈ ℕ: x > n → x ≥ 1',
      ),
      '∃ p ≥ n: P is ∃ p, p ≥ n ∧ P': (
        'theorem t(n ∈ ℕ): ∃ p ≥ n: p = p',
        'theorem t(n ∈ ℕ): ∃ p ∈ ℕ: p ≥ n ∧ p = p',
      ),
      'each name gets the condition': (
        'theorem t: ∀ a, b > 0: a + b > 0',
        'theorem t: ∀ a ∈ ℕ: a > 0 → ∀ b ∈ ℕ: b > 0 → a + b > 0',
      ),
    };
    pairs.forEach((label, pair) {
      test(label, () => expect(hashOf(pair.$1, 't'), hashOf(pair.$2, 't')));
    });
  });

  test('the bound variable takes the bound\'s type', () {
    final c = compileOne('theorem t: ∀ ε > (0 : ℝ): ε / 2 > 0\n');
    expectClean(c);
    final q = (declNamed(c, 'M', 't') as IrTheorem).statement as IrQuant;
    expect(q.binder.type, Prelude.real.term);
  });

  test('∉ binds over the set\'s element type', () {
    final c = compileOne(
      'definition S → Set(ℕ): {1}\ntheorem t: ∀ x ∉ S: x ≠ 1\n',
    );
    expectClean(c);
    final q = (declNamed(c, 'M', 't') as IrTheorem).statement as IrQuant;
    expect(q.binder.type, Prelude.nat.term);
  });

  test('the generated Lean uses the unfolded form', () {
    final c = compileOne('theorem t(n ∈ ℕ): ∃ p ≥ n: p ≥ n\n');
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(lean, contains('∃ p : ℕ, (p ≥ n) ∧ (p ≥ n)'));
  });
}
