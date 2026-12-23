// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// Since 0.83.0 `∈` finds Lean's global `Membership` instances (`Option`,
/// `List`, `Array`; `Multiset` since 0.127.0), and `\` is read at any type with an `SDiff` instance:
/// one in scope, or Lean's pointwise one at a function type.
void main() {
  group('∈ at a Lean collection', () {
    const option = 'extern Option(α: Type) → Type = Option from Init.Prelude\n';

    test('b ∈ o at Option', () {
      expectClean(
        compileOne('''
${option}theorem t(α: Type, o: Option(α), b: α, h: b ∈ o): b ∈ o
'''),
      );
    });

    test('a bounded quantifier over an Option', () {
      expectClean(
        compileOne('''
${option}theorem t(α: Type, o: Option(α)): ∀ b ∈ o: b = b
'''),
      );
    });

    test('a ∈ l at the prelude List', () {
      expectClean(
        compileOne('theorem t(α: Type, l: List(α), a: α, h: a ∈ l): a ∈ l\n'),
      );
    });

    test('a ∈ s at a Multiset, bounded too (0.127.0)', () {
      // `Multiset.finite_toSet`'s `{x | x ∈ s}`: refused before.
      const multiset =
          'extern Multiset(α: Type) → Type = Multiset '
          'from Mathlib.Data.Multiset.Defs\n';
      expectClean(
        compileOne('''
${multiset}theorem t(α: Type, s: Multiset(α)): {x: α | x ∈ s} = {x: α | x ∈ s}
theorem u(α: Type, s: Multiset(α)): ∀ b ∈ s: b = b
'''),
      );
    });

    test('∪ and ∩ at a Multiset and a List (0.135.0)', () {
      const multiset =
          'extern Multiset(α: Type(u)) → Type(u) = Multiset '
          'from Mathlib.Data.Multiset.Defs\n';
      for (final collection in ['Multiset', 'List']) {
        expectClean(
          compileOne(
            '${multiset}theorem t(α: Type, d: DecidableEq(α), '
            's: $collection(α), t: $collection(α), a: α): '
            'a ∈ (s ∪ t) ∩ s ↔ a ∈ (s ∪ t) ∩ s\n',
          ),
        );
        // Lean has no `\` at a multiset, and a list's is Mathlib's alone.
        expect(
          errorCodes(
            compileOne(
              '${multiset}theorem t(α: Type, s: $collection(α)): '
              '(s \\ s) = s\n',
            ),
          ),
          contains('PL3010'),
          reason: collection,
        );
      }
      // Both sides are of one collection.
      expect(
        errorCodes(
          compileOne(
            '${multiset}theorem t(α: Type, s: Multiset(α), l: List(α)): '
            '(s ∪ l) = s\n',
          ),
        ),
        contains('PL3001'),
      );
    });

    test('a set image over a collection that is no set is refused '
        '(0.127.0)', () {
      // `Set.image f l` at a list `l` does not type-check in Lean.
      final c = compileOne(
        'theorem t(l: List(ℕ)): {x + 1 | x ∈ l} = {x + 1 | x ∈ l}\n',
      );
      expect(errorCodes(c), contains('PL3010'));
      // Over the set of its elements, as the hint says.
      expectClean(
        compileOne(
          'theorem t(l: List(ℕ)): '
          '{x + 1 | x ∈ {y | y ∈ l}} = {x + 1 | x ∈ {y | y ∈ l}}\n',
        ),
      );
    });

    test('the element side is checked against the element type', () {
      final c = compileOne('''
${option}theorem t(α: Type, o: Option(α), n: ℕ): n ∈ o
''');
      expect(errorCodes(c), isNotEmpty);
    });

    test('∉ at Option, as a bounded binder', () {
      expectClean(
        compileOne('''
${option}theorem t(α: Type, o: Option(α)): ∀ b ∉ o: b = b
'''),
      );
    });

    // Lean has no `Union`, `HasSubset` or `SDiff` instance on these.
    for (final (name, statement) in [
      ('∪', 'o ∪ p = o'),
      ('∩', 'o ∩ p = o'),
      ('⊆', 'o ⊆ p'),
      ('\\', 'o \\ p = o'),
    ]) {
      test('$name at Option is still refused', () {
        final c = compileOne('''
${option}theorem t(α: Type, o: Option(α), p: Option(α)): $statement
''');
        expect(errorCodes(c), contains('PL3010'));
      });
    }

    test('an extern of another Lean name is no collection', () {
      final c = compileOne('''
extern Box(α: Type) → Type = X.Box from X
theorem t(α: Type, o: Box(α), b: α): b ∈ o
''');
      expect(errorCodes(c), contains('PL3010'));
    });
  });

  group('\\ at an SDiff instance', () {
    const sdiff = 'extern class SDiff(α: Type) → Type = SDiff from Init.Core\n';

    test('pointwise, at a function type, with a family of instances', () {
      expectClean(
        compileOne('''
${sdiff}theorem t(ι: Type, π: ι → Type, inst: (i: ι) → SDiff(π(i)), x: (i: ι) → π(i), y: (i: ι) → π(i)): x \\ y = (λ i: ι ↦ x(i) \\ y(i))
'''),
      );
    });

    test('a pointwise difference applies', () {
      expectClean(
        compileOne('''
${sdiff}theorem t(ι: Type, π: ι → Type, inst: (i: ι) → SDiff(π(i)), x: (i: ι) → π(i), y: (i: ι) → π(i), i: ι): (x \\ y)(i) = x(i) \\ y(i)
'''),
      );
    });

    test('at a type with an instance in scope', () {
      expectClean(
        compileOne('''
${sdiff}theorem t(α: Type, inst: SDiff(α), a: α, b: α): a \\ b = a \\ b
'''),
      );
    });

    test('a type with no instance is still refused', () {
      final c = compileOne('''
${sdiff}theorem t(ι: Type, β: Type, x: ι → β, y: ι → β): x \\ y = x
''');
      expect(errorCodes(c), contains('PL3010'));
    });

    test('an instance at one fibre is no pointwise instance', () {
      // `Pi.instSDiff` needs `∀ i, SDiff (π i)`; `SDiff (π c)` is not it.
      final c = compileOne('''
${sdiff}theorem t(ι: Type, π: ι → Type, c: ι, inst: SDiff(π(c)), x: (i: ι) → π(i), y: (i: ι) → π(i)): x \\ y = x
''');
      expect(errorCodes(c), contains('PL3010'));
    });

    test('pointwise at a codomain of sets', () {
      expectClean(
        compileOne(
          'theorem t(ι: Type, α: Type, x: ι → Set(α), y: ι → Set(α), i: ι): '
          '(x \\ y)(i) ⊆ x(i)\n',
        ),
      );
    });

    test('a set difference is unchanged', () {
      expectClean(
        compileOne('theorem t(α: Type, s: Set(α), u: Set(α)): s \\ u ⊆ s\n'),
      );
    });
  });
}
