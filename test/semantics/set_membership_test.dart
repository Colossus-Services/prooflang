// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Membership in Lean's set operations (since 0.89.0): `a ∈ insert b s`
/// meets `a = b ∨ a ∈ s`, `a ∈ {b}` meets `a = b`, `a ∈ sᶜ` meets `¬a ∈
/// s`, and a transparent extern's set builder (`SetRange(f)`) is unfolded
/// under `∈`, as Lean unfolds them at default transparency. And the image
/// `setImage(f, s)` is spelled as a function (what an import prints).
void main() {
  // Lean's class operations, as `import-lean` declares them.
  const operations = '''
extern class Insert(α: Type(u), γ: Type(v)) → Type(max(u, v)) = Insert

extern InsertInsert({α: Type(u)}, {γ: Type(v)}, self: Insert(α, γ), a: α, a': γ) → γ = Insert.insert

extern class Singleton(α: Type(u), β: Type(v)) → Type(max(u, v)) = Singleton

extern SingletonSingleton({α: Type(u)}, {β: Type(v)}, self: Singleton(α, β), a: α) → β = Singleton.singleton

extern class Compl(α: Type(u)) → Type(u) = Compl

extern ComplCompl({α: Type(u)}, self: Compl(α), a: α) → α = Compl.compl

extern SetRange({α: Type(u)}, {ι: Sort(v)}, f: ι → α) → Set(α) = Set.range unfolds to {x: α | ∃ y: ι: f(y) = x}
''';

  /// A theorem passing a proof of [given] where one of [expected] is
  /// needed, at `α`, `a: α`, `b: α` and `s: Set(α)`.
  String passing(String given, String expected) =>
      '''
theorem t(α: Type, a: α, b: α, s: Set(α), f: α → α, h: $given, g: (m: $expected) → ℕ): g(h) = 0
''';

  test('insert is its disjunction', () {
    expectClean(
      compileOne(
        '$operations\n${passing('a = b ∨ a ∈ s', 'a ∈ InsertInsert(b, s)')}',
      ),
    );
  });

  test('a singleton is its equation', () {
    expectClean(
      compileOne(
        '$operations\n${passing('a = b', 'a ∈ (SingletonSingleton(b): Set(α))')}',
      ),
    );
  });

  test('a complement is its negation', () {
    expectClean(
      compileOne('$operations\n${passing('¬a ∈ s', 'a ∈ ComplCompl(s)')}'),
    );
  });

  test('a transparent extern is unfolded under ∈', () {
    expectClean(
      compileOne(
        '$operations\n${passing('∃ y: α: f(y) = f(a)', 'f(a) ∈ SetRange(f)')}',
      ),
    );
  });

  test('not at another collection type', () {
    final c = compileOne(
      '$operations\n'
      'theorem t(α: Type, a: α, b: α, s: Finset(α), h: a = b ∨ a ∈ s, '
      'g: (m: a ∈ InsertInsert(b, s)) → ℕ): g(h) = 0\n',
    );
    expect(errorCodes(c), contains('PL3001'));
  });

  test('not the wrong disjunction', () {
    final c = compileOne(
      '$operations\n${passing('a = b ∨ b ∈ s', 'a ∈ InsertInsert(b, s)')}',
    );
    expect(errorCodes(c), contains('PL3001'));
  });

  group('∪, ∩, \\ of sets (0.91.0)', () {
    // At `t: Set(α)` too.
    String at(String given, String expected) =>
        '''
theorem t(α: Type, a: α, s: Set(α), t: Set(α), h: $given, g: (m: $expected) → ℕ): g(h) = 0
''';

    test('a union is a disjunction', () {
      expectClean(compileOne(at('a ∈ s ∨ a ∈ t', 'a ∈ s ∪ t')));
    });

    test('an intersection is a conjunction', () {
      expectClean(compileOne(at('a ∈ s ∧ a ∈ t', 'a ∈ s ∩ t')));
    });

    test('a difference is membership and not', () {
      expectClean(compileOne(at('a ∈ s ∧ ¬a ∈ t', 'a ∈ s \\ t')));
    });

    test('a difference meets `∉`, as Mathlib states it', () {
      expectClean(compileOne(at('a ∈ s ∧ a ∉ t', 'a ∈ s \\ t')));
    });

    test('a set literal on the left is a Set', () {
      expectClean(
        compileOne(
          'theorem t(a ∈ ℕ, t: Set(ℕ), h: a ∈ {1, 2} ∨ a ∈ t, '
          'g: (m: a ∈ {1, 2} ∪ t) → ℕ): g(h) = 0\n',
        ),
      );
    });

    test('under a binder, by its type', () {
      expectClean(
        compileOne(
          'theorem t(α: Type, a: α, t: Set(α), '
          'h: ∀ s: Set(α): a ∈ s ∨ a ∈ t, '
          'g: (m: ∀ s: Set(α): a ∈ s ∪ t) → ℕ): g(h) = 0\n',
        ),
      );
    });

    test('nested, through the left operand', () {
      expectClean(compileOne(at('(a ∈ s ∨ a ∈ t) ∧ a ∈ s', 'a ∈ (s ∪ t) ∩ s')));
    });

    test('not the wrong connective', () {
      expect(
        errorCodes(compileOne(at('a ∈ s ∧ a ∈ t', 'a ∈ s ∪ t'))),
        contains('PL3001'),
      );
    });

    test("not a Finset's", () {
      final c = compileOne(
        'theorem t(a ∈ ℕ, s: Finset(ℕ), t: Finset(ℕ), h: a ∈ s ∨ a ∈ t, '
        'g: (m: a ∈ s ∪ t) → ℕ): g(h) = 0\n',
      );
      expect(errorCodes(c), contains('PL3001'));
    });
  });

  group('membership approximation (0.93.0)', () {
    // Lean's `Subtype.coind`: its predicate `p` is implicit, fixed only by
    // `h`'s type.
    const coind = '''
extern Subtype({α: Sort(u)}, p: α → Prop) → Sort(max(1, u)) = Subtype

extern SubtypeCoind({α: Sort(u)}, {β: Sort(v)}, f: α → β, {p: β → Prop}, h: ∀ a: α: p(f(a)), a': α) → Subtype(p) = Subtype.coind
''';

    test('`?p(f(a))` against `f(a) ∈ s` is `λ x ↦ x ∈ s`', () {
      final c = compileOne(
        '$coind\n'
        'theorem t(α: Type, β: Type, f: α → β, s: Set(β), '
        'h: ∀ a: α: f(a) ∈ s, x: α): '
        '(SubtypeCoind(f, h, x): Subtype(λ b: β ↦ b ∈ s)) = '
        'SubtypeCoind(f, h, x)\n',
      );
      expectClean(c);
      final t = declNamed(c, 'M', 't') as IrTheorem;
      expect(const IrPrinter().term(t.statement), contains('↦ x ∈ s'));
    });

    test('not at `∉`, which Lean does not solve so', () {
      final c = compileOne(
        '$coind\n'
        'theorem t(α: Type, β: Type, f: α → β, s: Set(β), '
        'h: ∀ a: α: f(a) ∉ s, x: α): '
        'SubtypeCoind(f, h, x) = SubtypeCoind(f, h, x)\n',
      );
      expect(c.hasErrors, isTrue);
    });

    test('not when the collection mentions a bound variable', () {
      // `g(a)`: `a` is bound by `h`'s `∀`, not in `?p`'s context.
      final c = compileOne(
        '$coind\n'
        'theorem t(α: Type, β: Type, f: α → β, g: α → Set(β), '
        'h: ∀ a: α: f(a) ∈ g(a), x: α): '
        'SubtypeCoind(f, h, x) = SubtypeCoind(f, h, x)\n',
      );
      expect(c.hasErrors, isTrue);
    });

    test('not when the element does not match', () {
      final c = compileOne(
        '$coind\n'
        'theorem t(α: Type, β: Type, f: α → β, g: α → β, s: Set(β), '
        'h: ∀ a: α: g(a) ∈ s, x: α): '
        'SubtypeCoind(f, h, x) = SubtypeCoind(f, h, x)\n',
      );
      expect(c.hasErrors, isTrue);
    });
  });

  test('∉ is the negated predicate', () {
    expectClean(
      compileOne(
        '$operations\n${passing('¬(a = b ∨ a ∈ s)', 'a ∉ InsertInsert(b, s)')}',
      ),
    );
  });

  test('a root Lean name is the operation too', () {
    expectClean(
      compileOne(
        '$operations\n'
        'extern RootInsert({α: Type(u)}, {γ: Type(v)}, self: Insert(α, γ), '
        'a: α, a\': γ) → γ = insert\n'
        '${passing('a = b ∨ a ∈ s', 'a ∈ RootInsert(b, s)')}',
      ),
    );
  });

  test('not at a stated instance', () {
    final c = compileOne(
      '$operations\n'
      'theorem t(α: Type, a: α, b: α, s: Set(α), i: Insert(α, Set(α)), '
      'h: a = b ∨ a ∈ s, g: (m: a ∈ InsertInsert{i}(b, s)) → ℕ): '
      'g(h) = 0\n',
    );
    expect(errorCodes(c), contains('PL3001'));
  });

  test('a recursive extern unfolding to its own membership ends', () {
    // Each unfolding of `F(1)` meets `a ∈ F(1)` again: bounded by the
    // unification's budget, an ordinary error, not a stack overflow.
    final c = compileOne('''
extern F(n ∈ ℕ) → Set(ℕ) = Foo.f unfolds to match n:
    0 ↦ {x: ℕ | x = 0}
    k + 1 ↦ {x: ℕ | x ∈ F(k + 1)}

theorem t(a ∈ ℕ, h: a = 7, g: (m: a ∈ F(1)) → ℕ): g(h) = 0
''');
    expect(errorCodes(c), contains('PL3001'));
  });

  test('setImage is the image `{f(x) | x ∈ s}`', () {
    expectClean(
      compileOne(
        'theorem t(α: Type, β: Type, f: α → β, s: Set(α), '
        'h: setImage(f, s) = setImage(f, s), '
        'g: (m: setImage(f, s) = {f(x) | x ∈ s}) → ℕ): g(h) = 0\n',
      ),
    );
  });

  test('finsetImage is the image of a Finset', () {
    expectClean(
      compileOne(
        'theorem t(f: ℕ → ℕ, s: Finset(ℕ), '
        'h: finsetImage(f, s) = finsetImage(f, s), '
        'g: (m: finsetImage(f, s) = {f(x) | x ∈ s}) → ℕ): g(h) = 0\n',
      ),
    );
  });
}
