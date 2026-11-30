// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/native/native_tactics.dart';
import 'package:test/test.dart';

import 'native_support.dart';

/// Number theory over ℤ without Lean (0.30.0): `∣`, `/` and `%` on ℤ,
/// their proofs by ProofLang's tactics and prover, each checked by its
/// kernel.
void main() {
  group('divisibility, parity and congruences over ℤ (0.30.0)', () {
    const source = '''
definition Congruent(n, a, b ∈ ℤ) → Prop:
    n ∣ a - b
theorem dvd_neg(a, b ∈ ℤ, h: a ∣ b): a ∣ -b
theorem dvd_trans(a, b, c ∈ ℤ, h₁: a ∣ b, h₂: b ∣ c): a ∣ c
theorem associative(a, k, m ∈ ℤ): a * k * m = a * (k * m)
theorem negated(a, k ∈ ℤ): -(a * k) = a * -k
theorem combined(n, a, b, c, d, k, m ∈ ℤ, hk: a - b = n * k, hm: c - d = n * m): a + c - (b + d) = n * (k + m)
theorem twice(a, b, k ∈ ℤ, h: a - b = k): 2 * a - 2 * b = 2 * k
theorem substituted(a, b, c, k, m ∈ ℤ, hk: b = a * k, hm: c = b * m): c = a * (k * m)
theorem squared(n, k ∈ ℤ, hk: n = 2 * k + 1): n^2 - n = 2 * (2 * k^2 + k)
theorem halves(n ∈ ℤ, h: n % 2 = 0): n = 2 * (n / 2)
theorem odd_half(n ∈ ℤ, h: n % 2 = 1): n = 2 * (n / 2) + 1
theorem parity(n ∈ ℤ): n % 2 = 0 ∨ n % 2 = 1
theorem thirds(n ∈ ℤ): n % 3 = 2 ∨ n % 3 = 0 ∨ n % 3 = 1
theorem gap(n ∈ ℤ): n % 3 = 0 ∨ n % 3 = 2
theorem nonzero(b ∈ ℤ, hb: b > 0): b ≠ 0
theorem below(b ∈ ℤ, hb: b < -1): b ≠ 0
theorem halved(a ∈ ℤ, h: 2 * a = 2): a = 2
theorem either(n ∈ ℤ, h: n = 1): n = 1 ∨ n = 5
theorem crowded(n, a, b, c, d, k, m, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉ ∈ ℤ, e₁: x₁ = 1, e₂: x₂ = 2, e₃: x₃ = 3, e₄: x₄ = 4, e₅: x₅ = 5, e₆: x₆ = 6, e₇: x₇ = 7, e₈: x₈ = 8, e₉: x₉ = 9, hk: a - b = n * k, hm: c - d = n * m): a + c - (b + d) = n * (k + m)
theorem successor(a ∈ ℤ, j ∈ ℕ): a^(j + 1) = a^j * a
theorem successors(a, b ∈ ℤ, j ∈ ℕ): a^(j + 1) - b^(j + 1) = a * a^j - b^j * b
theorem cancelled(a ∈ ℤ, h: 2 * a = 2): a = 1
theorem quarters(n ∈ ℤ, h: n % 2 = 1): n % 4 = 1 ∨ n % 4 = 3
''';
    late NativeModule m;
    setUpAll(() => m = NativeModule(source, mathlib: true));

    /// Whether [name] is proved by [tactics] (the prover behind them, as in
    /// `build --native`), the kernel accepting the proof.
    bool proves(String name, String tactics) {
      final (statement, contextCount) = m.statements[name]!;
      final run = NativeTactics(m.env, m.prover, fallback: true);
      final proof = run.prove(statement, contextCount, tactics, 'M.$name');
      if (proof == null) {
        printOnFailure('$name not run: ${run.lastFailure}');
        return false;
      }
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    /// Whether the prover alone proves [name], the kernel accepting it.
    bool prover(String name) {
      final (statement, _) = m.statements[name]!;
      final proof = m.prover.prove(statement);
      if (proof == null) return false;
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    test('ring over ℤ: three atoms, and negation', () {
      // `a * k * m = a * (k * m)` overflowed the stack before 0.30.0: the
      // two normal forms compared by lazy unfolding, not as a `Bool`.
      expect(prover('associative'), isTrue);
      expect(prover('negated'), isTrue);
    });

    test('a divisor of b divides -b: `⟨-k, …⟩` at `∣`', () {
      expect(
        proves('dvd_neg', 'obtain ⟨k, hk⟩ := h\nexact ⟨-k, by rw [hk]; ring⟩'),
        isTrue,
      );
    });

    test('divisibility is transitive', () {
      expect(
        proves(
          'dvd_trans',
          'obtain ⟨k, hk⟩ := h₁\nobtain ⟨m, hm⟩ := h₂\n'
              'exact ⟨k * m, by rw [hm, hk]; ring⟩',
        ),
        isTrue,
      );
    });

    test('an equation as a combination of equations, products as atoms', () {
      // `linarith` over ℤ, as Mathlib's would: `n * (k + m)` and `n * k`
      // are related only as polynomials.
      expect(prover('combined'), isTrue);
      // A coefficient other than 1.
      expect(prover('twice'), isTrue);
      // Past the cap of equations: the newest are taken (`hk`, `hm`, just
      // stated), not the nine before them.
      expect(prover('crowded'), isTrue);
    });

    test('variables replaced by their equations, then a ring identity', () {
      // Two substitutions, the second exposed by the first.
      expect(prover('substituted'), isTrue);
      expect(prover('squared'), isTrue);
    });

    test('`/` and `%` read with the facts of Euclidean division', () {
      // Lean's `omega`: `n = 2 * (n / 2) + n % 2`, and `n % 2` known.
      expect(prover('halves'), isTrue);
      expect(prover('odd_half'), isTrue);
    });

    test('a remainder is one of its values, case by case', () {
      // `0 ≤ n % d < d` from the facts of `%`, the disjuncts in any order.
      expect(prover('parity'), isTrue);
      expect(prover('thirds'), isTrue);
      // A missing value (`1`): no case split is attempted, and no other
      // closer proves it.
      expect(prover('gap'), isFalse);
    });

    test('`≠` over ℤ from a strict order', () {
      expect(prover('nonzero'), isTrue);
      expect(prover('below'), isTrue);
    });

    test('what stays Lean\'s (COMPARISON.md, Limits)', () {
      // A fractional coefficient (½ of `h`), and values with a gap (`1`
      // and `3` of `n % 4`): no closer here is a decision procedure.
      expect(prover('cancelled'), isFalse);
      expect(prover('quarters'), isFalse);
    });

    test('`x ^ (e + 1)` is `x ^ e * x`, by `Int.pow_succ` (0.31.0)', () {
      // No definitional equality at ℤ (`Int.pow` is `Nat.pow` on `|x|`):
      // rewritten, then a ring identity.
      expect(prover('successor'), isTrue);
      expect(prover('successors'), isTrue);
    });

    test('nothing false is proved', () {
      expect(prover('halved'), isFalse);
    });

    test('`left` and `right` pick a disjunct', () {
      expect(proves('either', 'left\nexact h'), isTrue);
      final (statement, contextCount) = m.statements['either']!;
      final run = NativeTactics(m.env, m.prover, fallback: false);
      // `n = 5` is not `h`: `right` commits to it, and `exact h` fails.
      expect(
        run.prove(statement, contextCount, 'right\nexact h', 'M.either'),
        isNull,
      );
    });
  });
}
