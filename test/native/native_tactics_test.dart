// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/kernel/kernel_expr.dart' as k;
import 'package:prooflang/src/native/native_tactics.dart';
import 'package:test/test.dart';

import 'native_support.dart';

/// `by:` blocks run natively (`NativeTactics`), with the prover fallback
/// off: each proof here comes from the tactics themselves, and the kernel
/// must accept it.
void main() {
  /// Whether theorem `t` of [source] is proved by the tactic block [text]
  /// (and the kernel accepts the proof). With [fallback], goals the
  /// tactics leave go to the prover, as in `build --native`.
  bool runs(
    String source,
    String text, {
    bool mathlib = false,
    bool fallback = false,
  }) {
    final m = NativeModule(source, mathlib: mathlib);
    final (statement, contextCount) = m.statements['t']!;
    final tactics = NativeTactics(m.env, m.prover, fallback: fallback);
    final proof = tactics.prove(statement, contextCount, text, 'M.t');
    if (proof == null) {
      printOnFailure('not run: ${tactics.lastFailure}');
      var s = statement;
      final names = <String>[];
      while (s is k.Pi) {
        names.add('${s.name}');
        s = s.body;
      }
      printOnFailure('binders: $names (context $contextCount)');
      return false;
    }
    expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
    return true;
  }

  group('intro and exact', () {
    test('a library lemma applied to introduced variables', () {
      expect(
        runs(
          'theorem t: ∀ a, b ∈ ℕ: a + b = b + a',
          'intro a b\nexact Nat.add_comm a b',
        ),
        isTrue,
      );
    });

    test('hypotheses applied to each other', () {
      expect(
        runs('theorem t(p, q: Prop, hpq: p → q, hp: p): q', 'exact hpq hp'),
        isTrue,
      );
      expect(
        runs(
          'theorem t(p, q: Prop): (p → q) → (¬q → ¬p)',
          'intro hpq hnq hp\nexact hnq (hpq hp)',
        ),
        isTrue,
      );
    });

    test('implicit arguments solved by unification', () {
      // `not_or : ¬(a ∨ b) ↔ ¬a ∧ ¬b`, its `a`, `b` implicit.
      expect(
        runs(
          'theorem t(p, q: Prop): not (p or q) iff (not p and not q)',
          'exact not_or',
        ),
        isTrue,
      );
    });

    test('a higher-order pattern and a universe level', () {
      // `not_exists : (¬∃ x, p x) ↔ ∀ x, ¬p x`: `p` from `p x`, at the
      // universe of `α`.
      expect(
        runs(
          'theorem t(α: Type, p: α → Prop): (¬ ∃ x: α: p(x)) ↔ ∀ x: α: ¬p(x)',
          'exact not_exists',
        ),
        isTrue,
      );
    });

    test('dot notation and anonymous constructors', () {
      expect(
        runs('theorem t(a, b ∈ ℕ, h: a = b): b = a', 'exact h.symm'),
        isTrue,
      );
      expect(
        runs('theorem t(p, q: Prop, hp: p, hq: q): p ∧ q', 'exact ⟨hp, hq⟩'),
        isTrue,
      );
      expect(runs('theorem t: ∃ n ∈ ℕ: n = 2', 'exact ⟨2, rfl⟩'), isTrue);
    });

    test('a wrong term is not a proof', () {
      expect(runs('theorem t(a, b ∈ ℕ, h: a = b): b = a', 'exact h'), isFalse);
    });
  });

  group('other tactics', () {
    test('apply leaves the premises as goals', () {
      expect(
        runs(
          'theorem t(p, q: Prop, hpq: p → q, hp: p): q',
          'apply hpq\nexact hp',
        ),
        isTrue,
      );
    });

    test('constructor, then each field', () {
      expect(
        runs(
          'theorem t(p, q: Prop, hp: p, hq: q): p ∧ q',
          'constructor\nexact hp\nexact hq',
        ),
        isTrue,
      );
    });

    test('rfl, assumption and by_contra', () {
      expect(runs('theorem t(n ∈ ℕ): n + 0 = n', 'rfl'), isTrue);
      expect(runs('theorem t(p: Prop, hp: p): p', 'assumption'), isTrue);
      expect(
        runs(
          'theorem t(p: Prop): ¬¬p → p',
          'intro h\nby_contra hn\nexact h hn',
        ),
        isTrue,
      );
    });

    test('induction with cases', () {
      expect(
        runs('theorem t(n ∈ ℕ): 0 + n = n', '''
induction n with
| zero => rfl
| succ k ih => exact congrArg Nat.succ ih'''),
        isTrue,
      );
    });

    test('unfold, then an ℝ fact by its Mathlib name', () {
      // `mul_self_nonneg` resolves to the ℝ fact of `NativeReal.lean`.
      expect(
        runs(
          '''
definition Square(x ∈ ℝ) → ℝ:
    x * x

theorem t: ∀ x ∈ ℝ: Square(x) ≥ 0
''',
          'intro x\nunfold Square\nexact mul_self_nonneg x',
          mathlib: true,
        ),
        isTrue,
      );
    });

    test('a tactic outside the subset, without the prover, fails', () {
      expect(runs('theorem t(n ∈ ℕ): n + 0 = n', 'simp'), isFalse);
    });
  });

  group('sets (the Mathlib snapshot)', () {
    // One snapshot load per call: kept to a few.
    test('Set lemmas applied by unification', () {
      expect(
        runs(
          'theorem t(α: Type, A, B, C: Set(α), hab: A ⊆ B, hbc: B ⊆ C): '
              'A ⊆ C',
          'exact Set.Subset.trans hab hbc',
          mathlib: true,
        ),
        isTrue,
      );
    });

    test('membership of a set-builder set, by its predicate', () {
      expect(
        runs(
          '''
definition Evens → Set(ℕ):
    {n ∈ ℕ | ∃ k ∈ ℕ: n = 2 * k}

theorem t: 6 ∈ Evens
''',
          'exact ⟨3, rfl⟩',
          mathlib: true,
        ),
        isTrue,
      );
    });
  });

  group('rintro, obtain and arithmetic terms', () {
    test('destructuring ∧ and ∃, and rfl substitution', () {
      expect(
        runs('theorem t(p, q: Prop): p ∧ q → q', 'rintro ⟨hp, hq⟩\nexact hq'),
        isTrue,
      );
      // `m = 2 * a` substituted: the goal becomes `∃ k, 2 * a = 2 * k`.
      expect(
        runs(
          'theorem t: ∀ m ∈ ℕ: (∃ a ∈ ℕ: m = 2 * a) → ∃ k ∈ ℕ: m = 2 * k',
          'rintro m ⟨a, rfl⟩\nexact ⟨a, rfl⟩',
        ),
        isTrue,
      );
      expect(
        runs(
          'theorem t(p, q: Prop, h: p ∧ q): p',
          'obtain ⟨hp, _⟩ := h\nexact hp',
        ),
        isTrue,
      );
    });

    test('infix arithmetic in terms', () {
      expect(
        runs(
          'theorem t(a, b ∈ ℕ): ∃ k ∈ ℕ: k = a + b * 2',
          'exact ⟨a + b * 2, rfl⟩',
        ),
        isTrue,
      );
      // At ℝ, the numeral is ℝ's (as the native elaborator writes it).
      expect(
        runs(
          'theorem t(x ∈ ℝ): ∃ y ∈ ℝ: y = x * 2',
          'exact ⟨x * 2, rfl⟩',
          mathlib: true,
        ),
        isTrue,
      );
    });

    test('obtain with more than one pattern is not taken for one', () {
      // `h | h` (alternatives) is outside the subset: not run as `h`.
      expect(
        runs(
          'theorem t(p: Prop, h: p ∨ p): p',
          'obtain h | h := h\nexact h\nexact h',
        ),
        isFalse,
      );
    });
  });

  group('as Lean runs them', () {
    test('a universe level only an implicit binder fixes', () {
      // `absurd.{v} {a : Prop} {b : Sort v}`: `?b := q` must fix `?v`.
      expect(
        runs('theorem t(p, q: Prop, hp: p, hn: ¬p): q', 'exact absurd hp hn'),
        isTrue,
      );
      expect(
        runs(
          'theorem t(p, q: Prop, hp: p, hn: ¬p): q',
          'exact False.elim (hn hp)',
        ),
        isTrue,
      );
    });

    test('a goal apply left is seen with its sibling\'s solution', () {
      // `apply Nat.le_trans` leaves `a ≤ ?m` and `?m ≤ c`; `exact hab`
      // fixes `?m := b`, so `assumption` finds `hbc : b ≤ c`.
      expect(
        runs(
          'theorem t(a, b, c ∈ ℕ, hab: a ≤ b, hbc: b ≤ c): a ≤ c',
          'apply Nat.le_trans\nexact hab\nassumption',
        ),
        isTrue,
      );
    });

    test('constructor puts the witness last, and rfl fixes it', () {
      // Lean's order: `?w = 2` first, the witness `w` after; solving the
      // first solves the second.
      expect(runs('theorem t: ∃ n ∈ ℕ: n = 2', 'constructor\nrfl'), isTrue);
    });

    test('by_contra on a negation, and intros', () {
      expect(
        runs(
          'theorem t(p, q: Prop, hpq: q → p, hnp: ¬p): ¬q',
          'by_contra hq\nexact hnp (hpq hq)',
        ),
        isTrue,
      );
      expect(
        runs('theorem t(p, q: Prop): p → q → p', 'intros\nassumption'),
        isTrue,
      );
    });

    test('an unnamed intro shadows nothing', () {
      // `intro` names the introduced `n` inaccessibly (`n✝`): the text's
      // `n` is still the outer hypothesis, a proof of `p`.
      expect(
        runs('theorem t(p: Prop, n: p): ∀ k ∈ ℕ: p', 'intro\nexact n'),
        isTrue,
      );
      // And the introduced one cannot be named: `k` is unknown.
      expect(
        runs('theorem t(p: Prop, n: p): ∀ k ∈ ℕ: k = k', 'intro\nexact rfl'),
        isTrue,
      );
      expect(
        runs('theorem t(p: Prop): ∀ k ∈ ℕ: k = k', 'intro\nexact Eq.refl k'),
        isFalse,
      );
    });

    test('dot notation finds the type as written', () {
      // `h : a ≠ b`: `Ne.symm`, before `Ne` unfolds to a function.
      expect(
        runs('theorem t(a, b ∈ ℕ, h: a ≠ b): b ≠ a', 'exact h.symm'),
        isTrue,
      );
      expect(runs('theorem t(n ∈ ℕ): n ≤ n', 'rfl'), isTrue);
    });

    test('a term or combinator outside the subset goes to the prover', () {
      // Neither fails the block: the prover closes the goal.
      expect(
        runs(
          'theorem t(p: Prop): p → p',
          'exact fun x => x -- the identity',
          fallback: true,
        ),
        isTrue,
      );
      expect(
        runs(
          'theorem t(p, q: Prop, hp: p, hq: q): p ∧ q',
          'constructor <;> assumption',
          fallback: true,
        ),
        isTrue,
      );
    });
  });
}
