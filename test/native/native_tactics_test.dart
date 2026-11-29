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
  /// (and the kernel accepts the proof).
  bool runs(String source, String text, {bool real = false}) {
    final m = NativeModule(source, real: real);
    final (statement, contextCount) = m.statements['t']!;
    final tactics = NativeTactics(m.env, m.prover, fallback: false);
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
          real: true,
        ),
        isTrue,
      );
    });

    test('a tactic outside the subset, without the prover, fails', () {
      expect(runs('theorem t(n ∈ ℕ): n + 0 = n', 'simp'), isFalse);
    });
  });
}
