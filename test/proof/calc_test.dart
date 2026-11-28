// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import '../semantics/support.dart';

/// `calc:` chains: each link a type-checked relation with its own step, the
/// composite checked against the goal.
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
      '    calc:\n'
      '        (a + b) ^ 2\n'
      '        = a ^ 2 + 2 * a * b + b ^ 2\n'
      '        ≤ 2 * (a ^ 2 + b ^ 2)\n'
      '            by: nlinarith [sq_nonneg (a - b)]\n';

  test('round-trip through the canonical printer', () {
    final r = parseString(sq);
    expect(r.diagnostics, isEmpty);
    final printed = const AstPrinter().printModule(r.module);
    expect(printed, sq);
    expect(parseString(printed).module, r.module);
  });

  test('IR: terms, relations, and one proof per link', () {
    final c = compileOne(sq);
    expectClean(c);
    final p = (declNamed(c, 'M', 't') as IrTheorem).proof as IrCalcProof;
    expect(p.ops, [IrBinaryOp.eq, IrBinaryOp.le]);
    expect(p.terms, hasLength(3));
    expect(p.proofs.first, isA<IrStrategyProof>());
    expect(p.proofs.last, isA<IrTacticProof>());
  });

  group('the composite must be the goal', () {
    test('a chain ending elsewhere is an error', () {
      final c = compileOne(
        'theorem t(a ∈ ℕ): a + 0 = a\n'
        'proof t:\n'
        '    calc:\n'
        '        a + 0\n'
        '        = 0 + a\n',
      );
      expect(errorCodes(c), contains(TypeCodes.typeMismatch.id));
    });

    test('a weaker relation than the goal is an error', () {
      // ≤ chain for a < goal.
      final c = compileOne(
        'theorem t(a ∈ ℕ): a < a + 1\n'
        'proof t:\n'
        '    calc:\n'
        '        a\n'
        '        ≤ a + 1\n',
      );
      expect(errorCodes(c), contains(TypeCodes.typeMismatch.id));
    });

    test('a strict link makes the chain strict', () {
      expectClean(
        compileOne(
          'theorem t(a ∈ ℕ): a < a + 2\n'
          'proof t:\n'
          '    calc:\n'
          '        a\n'
          '        < a + 1\n'
          '        ≤ a + 2\n',
        ),
      );
    });

    test('relations that do not compose are an error', () {
      final c = compileOne(
        'theorem t(a ∈ ℕ): a < a\n'
        'proof t:\n'
        '    calc:\n'
        '        a\n'
        '        < a + 1\n'
        '        > a\n',
      );
      expect(errorCodes(c), contains(SemanticCodes.unsupportedConstruct.id));
    });
  });

  test('numerals take the chain\'s type, not ℕ', () {
    // `1 * 1` follows a real term, so it is real; the goal's `1` is too.
    expectClean(
      compileOne(
        'theorem t(x ∈ ℝ, h: x > 1): x ^ 2 > 1\n'
        'proof t:\n'
        '    calc:\n'
        '        x ^ 2\n'
        '        = x * x\n'
        '        > 1 * 1\n'
        '            by: nlinarith\n'
        '        = 1\n',
      ),
    );
  });

  test('a calculation can justify a claim and close a structured proof', () {
    expectClean(
      compileOne(
        'theorem t(x ∈ ℝ, h: x > 1): x ^ 2 > 1\n'
        'proof t:\n'
        '    have sq: x ^ 2 = x * x\n'
        '        calc:\n'
        '            x ^ 2\n'
        '            = x * x\n'
        '    calc:\n'
        '        x ^ 2\n'
        '        = x * x\n'
        '        > 1\n'
        '            by: nlinarith\n',
      ),
    );
  });

  test('the generated Lean is a calc with one `:= by` per link', () {
    final out = lean(sq);
    expect(
      out,
      contains(
        '  calc\n'
        '      ((a + b) ^ 2) = (((a ^ 2) + (((2 : ℝ) * a) * b)) + (b ^ 2)) := by\n',
      ),
    );
    expect(
      out,
      contains(
        '      _ ≤ ((2 : ℝ) * ((a ^ 2) + (b ^ 2))) := by\n'
        '        nlinarith [sq_nonneg (a - b)]\n',
      ),
    );
  });
}
