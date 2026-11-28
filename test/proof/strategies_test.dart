// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import '../semantics/support.dart';

/// The `induction`, `simplify` and `rewrite` strategies, and the lemma
/// index behind `simplify` without arguments.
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

  const sumTo =
      'definition sum_to(n ∈ ℕ) → ℕ:\n'
      '    match n:\n'
      '        0 ↦ 0\n'
      '        k + 1 ↦ sum_to(k) + (k + 1)\n';

  test('list arguments round-trip through the canonical printer', () {
    const src =
        'theorem t(n ∈ ℕ): n = n\n'
        '\n'
        'proof t:\n'
        '    strategy simplify(using = [Nat.add_zero, t])\n';
    final r = parseString(src);
    expect(r.diagnostics, isEmpty);
    expect(const AstPrinter().printModule(r.module), src);
  });

  test('a list outside a strategy argument is an error', () {
    final r = parseString('theorem t: [1] = [1]\n');
    expect(r.diagnostics, isNotEmpty);
  });

  group('argument validation', () {
    final cases = <String, String>{
      'induction needs `on`': 'strategy induction',
      'rewrite needs `using`': 'strategy rewrite',
      'unknown argument': 'strategy simplify(depth = 3)',
      '`on` takes a variable': 'strategy induction(on = 3)',
      '`using` takes a list': 'strategy simplify(using = t)',
      'no such variable': 'strategy induction(on = m)',
    };
    cases.forEach((label, step) {
      test(label, () {
        final c = compileOne('theorem t(n ∈ ℕ): n = n\nproof t: $step\n');
        expect(
          errorCodes(c),
          contains(SemanticCodes.invalidStrategyArgument.id),
        );
      });
    });
  });

  test('lemmas: ProofLang declarations resolve, other names are Lean', () {
    final c = compileOne(
      'theorem a(n ∈ ℕ): n + 0 = n\n'
      'theorem t(n ∈ ℕ): n + 0 = n\n'
      'proof t: strategy rewrite(using = [a, Nat.add_zero])\n',
    );
    expectClean(c);
    final t = declNamed(c, 'M', 't') as IrTheorem;
    final using = (t.proof as IrStrategyProof).args['using'] as IrLemmasArg;
    expect(using.lemmas.first.ref, const ConstRef('M', 'a'));
    expect(using.lemmas.last.leanName, 'Nat.add_zero');
  });

  test('induction on a parameter uses its Lean name', () {
    final out = lean(
      '${sumTo}theorem g(n ∈ ℕ): 2 * sum_to(n) = n * (n + 1)\n'
      'proof g: strategy induction(on = n)\n',
    );
    expect(out, contains('  induction n <;> first\n'));
    // The recursive definition is unfolded first.
    expect(out, contains('    | (intros; simp_all [M.sum_to]; ring; done)\n'));
  });

  test('induction on a ∀-bound variable introduces it by name', () {
    final out = lean(
      '${sumTo}theorem g: ∀ n ∈ ℕ: sum_to(n) ≥ n\n'
      'proof g: strategy induction(on = n)\n',
    );
    expect(out, contains('  intro n\n  induction n <;> first\n'));
  });

  test('simplify and rewrite emit the lemma list, then the portfolio', () {
    final out = lean(
      'definition double(n ∈ ℕ) → ℕ: n + n\n'
      'theorem d(n ∈ ℕ): double(n) = 2 * n\n'
      'proof d: strategy simplify(using = [double])\n'
      'theorem r(a ∈ ℕ, b ∈ ℕ): a * b = b * a\n'
      'proof r: strategy rewrite(using = [Nat.mul_comm])\n',
    );
    expect(out, contains('  intros\n  simp [M.double]\n  all_goals first\n'));
    expect(out, contains('  intros\n  rw [Nat.mul_comm]\n  all_goals first\n'));
  });

  group('review regressions', () {
    test('direct resolution against a theorem with implicit parameters', () {
      // b's obligation is a's; `exact` must not pass the implicit β.
      final out = lean(
        'theorem a(x: α): x = x\nproof a: strategy automatic\n'
        'theorem b(y: β): y = y\nproof b: strategy automatic\n',
      );
      expect(out, contains('  exact M.a y\n'));
    });

    test('a have claim resolves against a theorem with implicits', () {
      final out = lean(
        'theorem a(x: α): x = x\nproof a: strategy automatic\n'
        'theorem c(y: β): y = y\n'
        'proof c:\n'
        '    have h: y = y\n'
        '    by: exact h\n',
      );
      expect(out, contains('  have h : y = y := by\n    exact M.a y\n'));
    });

    test('only lemmas of visible modules are offered', () {
      // A and B are independent; B must not cite A's lemma.
      final c = compileSources({
        'proj/A.prooflang':
            'module A\n'
            'theorem t2: totient(2) = 1\nproof t2: by: rfl\n',
        'proj/B.prooflang':
            'module B\n'
            'theorem u: totient(2) + 0 = 1\nproof u: strategy simplify\n',
        'proj/C.prooflang':
            'module C\nimport A\n'
            'theorem v: totient(2) + 0 = 1\nproof v: strategy simplify\n',
      });
      expectClean(c);
      final env = c.environment;
      final gen = LeanCodegen(
        typeOf: (r) => env[r]?.type,
        structureOf: env.structure,
        externOf: env.extern,
        planner: ProofPlanner(),
      );
      String text(String m) =>
          gen.generate(moduleNamed(c, m), sourcePath: '$m.prooflang').text;
      text('A');
      expect(text('B'), contains('  simp []\n'));
      expect(text('C'), contains('  simp [A.t2]\n'));
    });

    test('a qualified lemma of a dotted module is its own declaration', () {
      final c = compileSources({
        'proj/Algebra/Groups.prooflang':
            'module Algebra.Groups\n'
            'theorem z(n ∈ ℕ): n + 0 = n\n'
            'theorem t(n ∈ ℕ): n + 0 = n\n'
            'proof t: strategy rewrite(using = [Algebra.Groups.z])\n',
      });
      expectClean(c);
      final t = declNamed(c, 'Algebra.Groups', 't') as IrTheorem;
      final using = (t.proof as IrStrategyProof).args['using'] as IrLemmasArg;
      expect(using.lemmas.single.ref, const ConstRef('Algebra.Groups', 'z'));
    });
  });

  group('lemma index', () {
    test('simplify without `using` uses earlier rewrite rules', () {
      final out = lean(
        'definition double(n ∈ ℕ) → ℕ: n + n\n'
        'theorem d(n ∈ ℕ): double(n) = 2 * n\n'
        'proof d: strategy simplify(using = [double])\n'
        'theorem p(n ∈ ℕ): double(n) + n = 3 * n\n'
        'proof p: strategy simplify\n',
      );
      expect(out, contains('  simp [M.d]\n'));
    });

    test('only rules whose left side occurs in the goal', () {
      final out = lean(
        'definition double(n ∈ ℕ) → ℕ: n + n\n'
        'definition triple(n ∈ ℕ) → ℕ: 3 * n\n'
        'theorem d(n ∈ ℕ): double(n) = 2 * n\n'
        'proof d: strategy simplify(using = [double])\n'
        'theorem tr(n ∈ ℕ): triple(n) = n + n + n\n'
        'proof tr: strategy simplify(using = [triple])\n'
        'theorem p(n ∈ ℕ): triple(n) = 3 * n\n'
        'proof p: strategy simplify\n',
      );
      expect(out, contains('  simp [M.tr]\n'));
      expect(out, isNot(contains('simp [M.d, M.tr]')));
    });

    test('a theorem is never its own lemma', () {
      final out = lean(
        'definition double(n ∈ ℕ) → ℕ: n + n\n'
        'theorem d(n ∈ ℕ): double(n) = 2 * n\n'
        'proof d: strategy simplify\n',
      );
      expect(out, contains('  simp []\n'));
    });
  });
}
