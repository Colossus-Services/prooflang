// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/native/native_tactics.dart';
import 'package:test/test.dart';

import 'native_support.dart';

/// Arithmetic over ℕ without Lean for strong induction (0.32.0): a
/// definition reaching two steps back, combinations of any number of
/// facts, truncated subtraction, `≠` and a term's few values, each proof
/// checked by ProofLang's kernel.
void main() {
  group('ℕ for strong induction (0.32.0)', () {
    const source = '''
definition fib(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        1 ↦ 1
        k + 2 ↦ fib(k) + fib(k + 1)
definition Prime(p ∈ ℕ) → Prop:
    p ≥ 2 ∧ ∀ d ∈ ℕ: d ∣ p → d = 1 ∨ d = p
theorem unfolds(k ∈ ℕ): fib(k + 2) = fib(k) + fib(k + 1)
theorem values: fib(10) = 55
theorem substituted(n, k ∈ ℕ, hk: n = k + 2): fib(n) = fib(k) + fib(k + 1)
theorem zero(n ∈ ℕ, e: n = 0): fib(n) = 0
theorem powers(k ∈ ℕ): 2^(k + 2) = 4 * 2^k
theorem four(n, k ∈ ℕ, a: fib(k) < 2^k, b: fib(k + 1) < 2^(k + 1), step: fib(n) = fib(k) + fib(k + 1), p: 2^n = 4 * 2^k): fib(n) < 2^n
theorem nested(f, g, y, k ∈ ℕ, a: f ≤ 2^(k + 1 + 2), b: 2^(k + 1) ≤ g, c: y ≤ 1): f + y ≤ 4 * g + 1
theorem halves(n ∈ ℕ, h: n % 2 = 0): n = 2 * (n / 2)
theorem bounded(n ∈ ℕ): n % 3 ≤ 2
theorem positive(n ∈ ℕ, h: n ≥ 1, p: n % 2 = 0): n / 2 ≥ 1
theorem parities(n ∈ ℕ): n % 2 = 0 ∨ n % 2 = 1
theorem undone(n ∈ ℕ, h: n ≥ 2): n - 2 + 2 = n
theorem kept(n ∈ ℕ, h: n ≥ 1): n - 2 + 2 = n
theorem below(m, d ∈ ℕ, le: d ≤ m, whole: d ≠ m): d < m
theorem two(d ∈ ℕ, nonzero: d ≠ 0, one: d ≠ 1): d ≥ 2
theorem values12(n ∈ ℕ, h: n ≥ 1, hn: n < 3): n = 1 ∨ n = 2
theorem gap(n ∈ ℕ, hn: n < 3): n = 0 ∨ n = 2
theorem order(n ∈ ℕ): n < 2 ∨ n ≥ 2
theorem middle(m ∈ ℕ): Prime(m) ∨ ¬Prime(m)
''';
    late NativeModule m;
    setUpAll(() => m = NativeModule(source));

    /// Whether the prover alone proves [name], the kernel accepting it.
    bool prover(String name) {
      final (statement, _) = m.statements[name]!;
      final proof = m.prover.prove(statement);
      if (proof == null) return false;
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    test('fib compiles: course-of-values recursion, by a window', () {
      // `fib(k + 2)` unfolds to `fib(k) + fib(k + 1)`, as Lean's equation
      // has it, and closed values compute.
      expect(prover('unfolds'), isTrue);
      expect(prover('values'), isTrue);
    });

    test('a substituted variable leaves an identity by unfolding', () {
      expect(prover('substituted'), isTrue);
      expect(prover('zero'), isTrue);
    });

    test('`b^(x + c)` is `b^c · b^x`', () {
      expect(prover('powers'), isTrue);
    });

    test('four facts combined, the coefficients by the simplex', () {
      // One or two facts with small coefficients do not suffice here; a
      // fractional solution is scaled, the factor cancelled.
      expect(prover('four'), isTrue);
    });

    test('the simplex reads powers as the kernel does', () {
      // `2^(k + 1 + 2)` is `4 · (2 · 2^k)`, and `2^(k + 1)` is `2 · 2^k`,
      // to the kernel and to the simplex alike: one atom `2^k`, and the
      // coefficients the simplex finds pass the kernel's check.
      expect(prover('nested'), isTrue);
    });

    test('`/` and `%` with the facts of division (0.33.0)', () {
      expect(prover('halves'), isTrue);
      expect(prover('bounded'), isTrue);
      expect(prover('parities'), isTrue);
    });

    test('by contradiction, tight over ℕ (0.33.0)', () {
      // `2q ≥ 1` gives `q ≥ 1` over ℕ only: its negation `q ≤ 0` is what
      // the rational simplex refutes.
      expect(prover('positive'), isTrue);
    });

    test('truncated subtraction undone where it does not truncate', () {
      expect(prover('undone'), isTrue);
      // `n ≥ 1` does not give `2 ≤ n`: no fact, and `n - 2 + 2 = n` is
      // false at n = 1.
      expect(prover('kept'), isFalse);
    });

    test('`≠` hypotheses split into `<` and `>`', () {
      expect(prover('below'), isTrue);
      expect(prover('two'), isTrue);
    });

    test('a term bounded to a few values, case by case', () {
      expect(prover('values12'), isTrue);
      // A missing value (`1`): no split, and the goal is false at 1.
      expect(prover('gap'), isFalse);
    });

    test('the order\'s two cases, and excluded middle', () {
      expect(prover('order'), isTrue);
      expect(prover('middle'), isTrue);
    });
  });

  group('native tactics for strong induction (0.32.0)', () {
    /// Whether theorem `t` of [source] is proved by [text], the prover
    /// behind finishing tactics only with [fallback], the kernel accepting
    /// it.
    bool runs(String source, String text, {bool fallback = false}) {
      final m = NativeModule(source);
      final (statement, contextCount) = m.statements['t']!;
      final run = NativeTactics(m.env, m.prover, fallback: fallback);
      final proof = run.prove(statement, contextCount, text, 'M.t');
      if (proof == null) {
        printOnFailure('not run: ${run.lastFailure}');
        return false;
      }
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    test('`obtain p : T := t`: the term at the stated type', () {
      expect(
        runs(
          'theorem t(n ∈ ℕ, h: n = 1 ∨ n = 2): n ≥ 1',
          'obtain rfl | rfl : n = 1 ∨ n = 2 := h\n'
              '· decide\n'
              '· decide',
          // `decide` is a finishing tactic: the prover's.
          fallback: true,
        ),
        isTrue,
      );
    });

    test('`match n with` on a natural number (0.33.0)', () {
      const fib = '''
definition fib(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        1 ↦ 1
        k + 2 ↦ fib(k) + fib(k + 1)
''';
      // The cases `0`, `1`, `k + 2`, with `h` (it mentions `n`) reverted
      // and introduced again in each.
      expect(
        runs(
          '${fib}theorem t(n ∈ ℕ, h: n ≥ 1): fib(n) ≥ 1',
          'induction n using Nat.strongRecOn with\n'
              '| ind n ih =>\n'
              '  match n with\n'
              '  | 0 => omega\n'
              '  | 1 => decide\n'
              '  | k + 2 =>\n'
              '    have a := ih (k + 1) (by omega) (by omega)\n'
              '    show fib k + fib (k + 1) ≥ 1\n'
              '    omega',
          fallback: true,
        ),
        isTrue,
      );
      // A pattern outside the shapes goes to the prover whole.
      expect(
        runs(
          '${fib}theorem t(n ∈ ℕ): fib(n) = fib(n)',
          'match n with\n'
              '| 0 => rfl\n'
              '| 2 => rfl\n'
              '| k + 3 => rfl',
          fallback: true,
        ),
        isTrue,
      );
    });

    test('`h.2.1`: projections in a chain', () {
      expect(
        runs(
          'theorem t(a, b, c ∈ ℕ, h: a = 1 ∧ b = 2 ∧ c = 3): b = 2',
          'exact h.2.1',
        ),
        isTrue,
      );
    });
  });
}
