// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import '../semantics/support.dart';

/// Structured proofs: `have` claims in ProofLang, each justified, then the
/// goal.
void main() {
  String lean(String source) {
    final c = compileOne(source);
    expectClean(c);
    final env = c.environment;
    return LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
  }

  const sq =
      'theorem t(a ∈ ℝ, b ∈ ℝ): (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2)\n'
      '\n'
      'proof t:\n'
      '    have expand: (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2\n'
      '    have nonneg: (a - b) ^ 2 ≥ 0\n'
      '        by: positivity\n'
      '    strategy automatic\n';

  test('round-trip through the canonical printer', () {
    for (final src in [
      sq,
      // No closing step: the goal is closed by `strategy automatic`.
      'theorem t(n ∈ ℕ): n + 0 = n\n\nproof t:\n    have h: n = n\n',
      // A block `by:` under a claim.
      'theorem t(n ∈ ℕ): n = n\n\n'
          'proof t:\n'
          '    have h: n + 0 = n\n'
          '        by:\n'
          '            simp\n'
          '    by: rfl\n',
    ]) {
      final r = parseString(src);
      expect(r.diagnostics, isEmpty, reason: src);
      final printed = const AstPrinter().printModule(r.module);
      expect(printed, src);
      expect(parseString(printed).module, r.module);
    }
  });

  test('`have` stays an ordinary name outside proofs', () {
    expectClean(compileOne('definition have(n ∈ ℕ) → ℕ: n\n'));
  });

  test('claims are elaborated: an ill-typed claim is an error', () {
    final c = compileOne(
      'theorem t(n ∈ ℕ): n = n\n'
      'proof t:\n'
      '    have bad: n = {1}\n',
    );
    expect(c.hasErrors, isTrue);
  });

  test('a claim may only use names in scope', () {
    final c = compileOne(
      'theorem t(n ∈ ℕ): n = n\n'
      'proof t:\n'
      '    have bad: m = n\n',
    );
    expect(errorCodes(c), contains(SemanticCodes.unknownName.id));
  });

  test('the closing step must come last', () {
    final r = parseString(
      'theorem t(n ∈ ℕ): n = n\n'
      'proof t:\n'
      '    have a: n = n\n'
      '    strategy automatic\n'
      '    have b: n = n\n',
    );
    expect(
      r.diagnostics.map((d) => d.code),
      contains(ParseCodes.expectedProofStep),
    );
  });

  test('a law cannot be proved by a structured proof', () {
    // Law proofs take a single step; `have` there is a parse error.
    final r = parseString(
      'instance I: S:\n'
      '    laws:\n'
      '        l: have h: 1 = 1\n',
    );
    expect(r.diagnostics, isNotEmpty);
  });

  test('IR: each claim is under the context and the earlier claims', () {
    final c = compileOne(sq);
    expectClean(c);
    final t = declNamed(c, 'M', 't') as IrTheorem;
    final p = t.proof as IrStructuredProof;
    expect(p.haves.map((h) => h.name), ['expand', 'nonneg']);
    expect(p.haves.first.proof, isA<IrStrategyProof>());
    expect(p.haves.last.proof, isA<IrTacticProof>());
    expect(p.conclusion, isA<IrStrategyProof>());
    // Distinct claims have distinct obligation ids.
    expect(p.haves.first.id, isNot(p.haves.last.id));
  });

  test('the generated Lean has one `have … := by` per claim', () {
    final out = lean(sq);
    expect(
      out,
      contains(
        '  have expand : ((a + b) ^ 2) = '
        '(((a ^ 2) + (((2 : ℝ) * a) * b)) + (b ^ 2)) := by\n'
        '    first\n',
      ),
    );
    expect(
      out,
      contains(
        '  have nonneg : ((a - b) ^ 2) ≥ (0 : ℝ) := by\n    positivity\n',
      ),
    );
  });

  test('a claim stated by an earlier theorem is resolved directly', () {
    final out = lean(
      'theorem add_zero(n ∈ ℕ): n + 0 = n\n'
      'proof add_zero: strategy automatic\n'
      'theorem t(n ∈ ℕ): n + 0 + 0 = n\n'
      'proof t:\n'
      '    have once: n + 0 = n\n'
      '    strategy automatic\n',
    );
    // Same sequent (n : ℕ ⊢ n + 0 = n) as `add_zero`.
    expect(
      out,
      contains('  have once : (n + 0) = n := by\n    exact M.add_zero n\n'),
    );
  });
}
