// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Mathlib's filters at a type of any universe, `s ∈ f` at a filter, whose
/// members are sets, and `l₁ ⊆ l₂` at a list or a multiset (since 0.130.0).
void main() {
  group('a filter', () {
    test('is over a type of any universe', () {
      expectClean(
        compileOne(
          'theorem t(α: Type(u), β: Type(v), m: α → β, f: Filter(α), '
          'g: Filter(β), h: Tendsto(m, f, g)): Tendsto(m, f, g)\n'
          'proof t: by: exact h\n',
        ),
      );
    });

    test('limits still elaborate at Type', () {
      expectClean(
        compileOne(
          'theorem t(a: ℕ → ℝ, L: ℝ, h: Tendsto(a, atTop, nhds(L))): '
          'Tendsto(a, atTop, nhds(L))\n'
          'proof t: by: exact h\n',
        ),
      );
    });

    test('has sets as members', () {
      expectClean(
        compileOne(
          'theorem t(α: Type(u), f: Filter(α), s: Set(α), h: s ∈ f): s ∈ f\n'
          'proof t: by: exact h\n',
        ),
      );
    });

    test("fixes a member's type: a set builder needs none", () {
      final c = compileOne(
        'theorem t(f: Filter(ℕ), h: {x: ℕ | x > 0} ∈ f): '
        '{x: ℕ | x > 0} ∈ f\n'
        'proof t: by: exact h\n',
      );
      expectClean(c);
    });

    test('bounds a binder by its members', () {
      final c = compileOne(
        'theorem t(α: Type(u), f: Filter(α)): ∀ s ∈ f: s = s\n'
        'proof t: by: exact fun _ _ => rfl\n',
      );
      expectClean(c);
      final t = declNamed(c, 'M', 't') as IrTheorem;
      expect(const IrPrinter().term(t.statement), contains('∈ f'));
    });

    test('has no element of its type as a member', () {
      final c = compileOne(
        'theorem t(α: Type(u), f: Filter(α), a: α): a ∈ f\n',
      );
      expect(errorCodes(c), contains('PL3001'));
    });

    test('is no set: `⊆` and `∪` are refused', () {
      for (final op in ['⊆', '∪']) {
        final c = compileOne(
          'theorem t(α: Type(u), f: Filter(α), g: Filter(α)): '
          '(f $op g) = (f $op g)\n',
        );
        expect(errorCodes(c), contains(TypeCodes.notASet.id), reason: op);
      }
    });
  });

  group('⊆ at a list or a multiset', () {
    const multiset =
        'extern Multiset(α: Type(u)) → Type(u) = Multiset '
        'from Mathlib.Data.Multiset.Defs\n';

    test('is Lean\'s', () {
      for (final c in ['List', 'Multiset']) {
        expectClean(
          compileOne(
            '$multiset'
            'theorem t(α: Type(u), l: $c(α), m: $c(α), h: l ⊆ m): l ⊆ m\n'
            'proof t: by: exact h\n',
          ),
        );
      }
    });

    // `a ⊆ c` by a calculation through `b`, at [collection].
    Compilation chain(String collection) => compileOne(
      '$multiset'
      'theorem t(α: Type, a: $collection(α), b: $collection(α), '
      'c: $collection(α), h: a ⊆ b, k: b ⊆ c): a ⊆ c\n'
      'proof t:\n'
      '    calc:\n'
      '        a\n'
      '        ⊆ b\n'
      '            by: exact h\n'
      '        ⊆ c\n'
      '            by: exact k\n',
    );

    test('chains in a calculation at a list', () {
      expectClean(chain('List'));
    });

    test('does not chain at a multiset, which Lean cannot compose', () {
      final c = chain('Multiset');
      expect(errorCodes(c), [SemanticCodes.unsupportedConstruct.id]);
    });

    test('is not between a list and another collection', () {
      final c = compileOne(
        'theorem t(α: Type(u), l: List(α), s: Set(α)): l ⊆ s\n',
      );
      expect(errorCodes(c), contains('PL3001'));
    });

    test('is refused at an Option, which has none', () {
      final c = compileOne(
        'extern Option(α: Type(u)) → Type(u) = Option\n'
        'theorem t(α: Type(u), a: Option(α), b: Option(α)): a ⊆ b\n',
      );
      expect(errorCodes(c), [TypeCodes.notASet.id]);
    });

    test('leaves `∪` and `∩` of options refused', () {
      for (final op in ['∪', '∩']) {
        final c = compileOne(
          'extern Option(α: Type(u)) → Type(u) = Option\n'
          'theorem t(α: Type(u), l: Option(α), m: Option(α)): '
          '(l $op m) = (l $op m)\n',
        );
        expect(errorCodes(c), contains(TypeCodes.notASet.id), reason: op);
      }
    });
  });
}
