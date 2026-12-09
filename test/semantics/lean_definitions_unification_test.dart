// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// The unifier's fallbacks for Lean definitions met in `Mathlib.Data.
/// Option.Basic` (since 0.87.0): `∈` at an `Option` is `x = some a`, and a
/// bounded quantifier is its unbounded form.
void main() {
  const option = '''
extern Option(α: Type) → Type = Option from Init.Prelude

extern OptionSome({α: Type}, val: α) → Option(α) = Option.some from Init.Prelude

extern UseMem({α: Type}, x: Option(α), a: α, h: a ∈ x) → Prop = UseMem

extern UseEq({α: Type}, x: Option(α), a: α, h: x = OptionSome(a)) → Prop = UseEq
''';

  group('membership in an Option is an equation', () {
    test('an equation where a membership is expected', () {
      final c = compileOne('''
$option
definition d(x: Option(ℕ), a ∈ ℕ, h: x = OptionSome(a)) → Prop: UseMem(x, a, h)
''');
      expectClean(c);
    });

    test('a membership where an equation is expected', () {
      final c = compileOne('''
$option
definition d(x: Option(ℕ), a ∈ ℕ, h: a ∈ x) → Prop: UseEq(x, a, h)
''');
      expectClean(c);
    });

    test('not at another element', () {
      final c = compileOne('''
$option
definition d(x: Option(ℕ), a ∈ ℕ, b ∈ ℕ, h: x = OptionSome(b)) → Prop: UseMem(x, a, h)
''');
      expect(errorCodes(c), contains('PL3001'));
    });

    test('by the root alias `some` too', () {
      final c = compileOne('''
$option
extern OptSome({α: Type}, v: α) → Option(α) = some

definition d(x: Option(ℕ), a ∈ ℕ, h: x = OptSome(a)) → Prop: UseMem(x, a, h)
''');
      expectClean(c);
    });

    test('not at an open collection, which it would assign any type', () {
      // `SetMem`'s `s` is a `Set`: `h`, an Option's equation, is no proof
      // of `a ∈ s` for any `s`.
      final c = compileOne('''
$option
extern SetMem({α: Type}, {s: Set(α)}, {a: α}, h: a ∈ s) → Prop = SetMem

definition d(y: Option(ℕ), b ∈ ℕ, h: y = OptionSome(b)) → Prop: SetMem(h)
''');
      expect(c.hasErrors, isTrue);
    });

    test('not without Lean\'s Option.some', () {
      // `Some` names another constant: no equation is Option's membership.
      final c = compileOne('''
$option
extern Some({α: Type}, val: α) → Option(α) = Other.some

definition d(x: Option(ℕ), a ∈ ℕ, h: x = Some(a)) → Prop: UseMem(x, a, h)
''');
      expect(errorCodes(c), contains('PL3001'));
    });
  });

  group('a bounded quantifier is its unbounded form', () {
    const uses = '''
extern UseAll({α: Type}, s: Set(α), p: α → Prop, h: ∀ a: α: a ∈ s → p(a)) → Prop = UseAll

extern UseSome({α: Type}, s: Set(α), p: α → Prop, h: ∃ a: α: a ∈ s ∧ p(a)) → Prop = UseSome
''';

    test('∀', () {
      final c = compileOne('''
$uses
definition d(s: Set(ℕ), p: ℕ → Prop, h: ∀ a ∈ s: p(a)) → Prop: UseAll(s, p, h)
''');
      expectClean(c);
    });

    test('∃', () {
      final c = compileOne('''
$uses
definition d(s: Set(ℕ), p: ℕ → Prop, h: ∃ a ∈ s: p(a)) → Prop: UseSome(s, p, h)
''');
      expectClean(c);
    });

    test('not with another connective', () {
      // `∀ a ∈ s: p(a)` is an implication, not a conjunction.
      final c = compileOne('''
extern UseAnd({α: Type}, s: Set(α), p: α → Prop, h: ∀ a: α: a ∈ s ∧ p(a)) → Prop = UseAnd

definition d(s: Set(ℕ), p: ℕ → Prop, h: ∀ a ∈ s: p(a)) → Prop: UseAnd(s, p, h)
''');
      expect(errorCodes(c), contains('PL3001'));
    });
  });
}
