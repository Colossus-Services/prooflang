// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// Semantic identity (`doc/semantic_model.md` §5): sources that differ only
/// in how something is *written* share a hash; sources that say different
/// things do not.
void main() {
  group('same meaning, same hash', () {
    final groups = <String, List<String>>{
      'spelling, parameters vs ∀, ASCII vs Unicode': [
        'theorem t: ∀ a, b ∈ ℕ: a + b = b + a',
        'theorem t(a, b ∈ ℕ): a + b = b + a',
        'theorem t: forall a in NaturalNumbers: forall b in Nat: a + b = b + a',
        'theorem t(a ∈ ℕ): ∀ b: ℕ: a + b = b + a',
      ],
      'bound-variable names': [
        'theorem t: ∀ x ∈ ℝ: x * x ≥ 0',
        'theorem t: ∀ y ∈ ℝ: y * y ≥ 0',
      ],
      'given/prove vs parameters, hypothesis names': [
        'theorem t:\n    given:\n        a, b ∈ ℝ\n        a > 0\n    prove:\n        a + b > b',
        'theorem t(a, b ∈ ℝ, h: a > 0): a + b > b',
        'theorem t(a, b ∈ ℝ, positive: a > 0): a + b > b',
        'theorem t: ∀ a, b ∈ ℝ: a > 0 → a + b > b',
      ],
      '> vs flipped <, ≠ vs ¬ =, ∉ vs ¬ ∈': [
        'theorem t(a, b ∈ ℝ): a > b → b ≠ a',
        'theorem t(a, b ∈ ℝ): b < a → ¬(b = a)',
      ],
      'bounded quantifier vs explicit implication': [
        'definition S → Set(ℕ): {0}\n'
            'theorem t: ∀ x ∈ S: x ≥ 0',
        'definition S → Set(ℕ): {0}\n'
            'theorem t: ∀ x: ℕ: x ∈ S → x ≥ 0',
      ],
    };
    groups.forEach((label, sources) {
      test(label, () {
        final hashes = {for (final s in sources) hashOf(s, 't')};
        expect(hashes, hasLength(1), reason: sources.join('\n---\n'));
      });
    });

    test('renaming a used definition keeps its dependants\' identity', () {
      final a = hashOf(
        'definition sq(x ∈ ℝ) → ℝ: x * x\n'
            'theorem t(x ∈ ℝ): sq(x) ≥ 0',
        't',
      );
      final b = hashOf(
        'definition square(x ∈ ℝ) → ℝ: x * x\n'
            'theorem t(x ∈ ℝ): square(x) ≥ 0',
        't',
      );
      expect(a, b);
    });

    test('the theorem name itself is not part of its identity', () {
      expect(
        hashOf('theorem a: ∀ n ∈ ℕ: n = n', 'a'),
        hashOf('theorem b: ∀ n ∈ ℕ: n = n', 'b'),
      );
    });
  });

  group('different meaning, different hash', () {
    final pairs = <String, (String, String)>{
      'commuted operands (a theorem, not an identity)': (
        'theorem t(a, b ∈ ℕ): a + b = b',
        'theorem t(a, b ∈ ℕ): b + a = b',
      ),
      'different number type': (
        'theorem t: ∀ x ∈ ℕ: x ≥ 0',
        'theorem t: ∀ x ∈ ℤ: x ≥ 0',
      ),
      '∀ vs ∃': ('theorem t: ∀ x ∈ ℕ: x = x', 'theorem t: ∃ x ∈ ℕ: x = x'),
      'binder order matters': (
        'theorem t(a ∈ ℕ, b ∈ ℤ): a = a',
        'theorem t(b ∈ ℤ, a ∈ ℕ): a = a',
      ),
      'a hypothesis is part of the statement': (
        'theorem t(a ∈ ℝ, h: a > 0): a ≥ 0',
        'theorem t(a ∈ ℝ): a ≥ 0',
      ),
      'a different literal': (
        'theorem t: ∀ n ∈ ℕ: n + 0 = n',
        'theorem t: ∀ n ∈ ℕ: n + 1 = n',
      ),
    };
    pairs.forEach((label, pair) {
      test(label, () {
        expect(hashOf(pair.$1, 't'), isNot(hashOf(pair.$2, 't')));
      });
    });
  });

  test('hashes are stable across runs (determinism)', () {
    const src =
        'theorem t:\n    given:\n        x ∈ ℝ\n    prove:\n        |x| ≥ 0';
    expect(hashOf(src, 't'), hashOf(src, 't'));
    expect(hashOf(src, 't'), startsWith('pl1:'));
  });
}
