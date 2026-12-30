// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// The Lean written for forms Lean rejected before 0.149.0: a hypothesis or λ
/// whose first argument is an instance, an absolute value next to another, and
/// an inverse at a type synonym. Lean itself checks them on
/// `LinearAlgebra.Multilinear.Basic`, `Algebra.Order.Group.Abs` and
/// `Analysis.Complex.Circle` (the `import_roundtrip_*_test.dart` pins).
void main() {
  /// The Lean generated for loose module `M` of [source].
  String lean(String source) {
    final c = compileOne(source);
    expectClean(c);
    final env = c.environment;
    return LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      unfoldingOf: env.anyUnfolding,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
  }

  group('an argument that takes an instance first', () {
    // `MultilinearMap.mk`, whose laws are `∀ [DecidableEq ι], …`.
    const laws = '''
extern class Decides(ι: Type) → Type = Foo.Decides from Foo

extern Lawful(ι: Type) → Type = Foo.Lawful from Foo

extern LawfulMk({ι: Type}, f: ι → ℕ, zero: (∀ x: Decides(ι): ∀ i: ι: f(i) = 0)) → Lawful(ι) = Foo.Lawful.mk from Foo

extern Run({ι: Type}, self: Lawful(ι), i: ι) → ℕ = Foo.Lawful.run from Foo projects field 1 of LawfulMk
''';

    test('is given whole, not at an instance Lean finds', () {
      final text = lean('''
$laws
theorem t(ι: Type, f: ι → ℕ, h: (∀ x: Decides(ι): ∀ i: ι: f(i) = 0)): LawfulMk(f, h) = LawfulMk(f, h)
''');
      expect(text, contains('Foo.Lawful.mk f @h'));
    });

    test('is so written out, too', () {
      final text = lean('''
$laws
theorem t(ι: Type, f: ι → ℕ, h: (∀ x: Decides(ι): ∀ i: ι: f(i) = 0)): LawfulMk(f, (λ x: Decides(ι) ↦ λ i: ι ↦ h(i))) =LawfulMk(f, h)
''');
      expect(text, contains('@(fun (x : Foo.Decides ι) (i : ι) =>'));
    });

    test("and in the checks of the constructor's type and projection", () {
      final checks = lean('$laws\ntheorem t(l: Lawful(ℕ)): l = l\n');
      expect(checks, contains('  Foo.Lawful.mk f @zero\n'));
      expect(checks, contains('(@Foo.Lawful.mk ι f @zero)'));
    });

    test('a λ applied to its instance is no argument', () {
      // Lean takes no `@` before what is applied ("unexpected syntax").
      final text = lean('''
$laws
theorem t(ι: Type, x: Decides(ι)): (λ y: Decides(ι) ↦ 0)(x) = 0
''');
      expect(text, contains('(fun (y : Foo.Decides ι) => '));
      expect(text, isNot(contains('@(fun')));
    });

    test('any other argument is as before', () {
      final text = lean('''
extern Plain({ι: Type}, f: ι → ℕ, zero: (∀ i: ι: f(i) = 0)) → ℕ = Foo.plain from Foo

theorem t(ι: Type, f: ι → ℕ, h: (∀ i: ι: f(i) = 0)): Plain(f, h) = Plain(f, (λ i: ι ↦ h(i)))
''');
      expect(text, isNot(contains('@h')));
      expect(text, isNot(contains('@(fun')));
    });
  });

  test('an absolute value beside another is not the Boolean "or"', () {
    final text = lean('theorem t(a ∈ ℤ, b ∈ ℤ): ||a| - |b|| ≤ |a - b|\n');
    expect(text, contains('|(|a| - |b|)|'));
    expect(text, contains('|a - b|'));
    expect(text, isNot(contains('||')));
  });

  test('an inverse at a type synonym states its type', () {
    // `@Subtype.val ℂ p (Inv.inv z)` read `Inv.inv z` at the subtype that
    // `Circle` unfolds to, which has no inverse of its own.
    const synonyms = '''
extern Sub({α: Type}, p: α → Prop) → Type = Subtype from Init.Prelude

extern Val({α: Type}, {p: α → Prop}, self: Sub(p)) → α = Subtype.val from Init.Prelude

extern Round → Type = Foo.Round from Foo unfolds to Sub(λ n: ℝ ↦ n = 1)

extern roundGroup → Group(Round) = Foo.roundGroup from Foo
''';
    final text = lean(
      '$synonyms\n'
      'theorem t(z: Round): Val{α := ℝ, p := (λ n: ℝ ↦ n = 1)}(inv(z)) = '
      'Val{α := ℝ, p := (λ n: ℝ ↦ n = 1)}(inv(z))\n',
    );
    expect(text, contains(' : Foo.Round)'));
  });

  test('a scalar action at a type synonym states its type (0.153.0)', () {
    // `(σ • w).1` for a place `w` of a number field, whose type unfolds to a
    // subtype the action is not on.
    final text = lean('''
extern Sub({α: Type}, p: α → Prop) → Type = Subtype from Init.Prelude

extern Val({α: Type}, {p: α → Prop}, self: Sub(p)) → α = Subtype.val from Init.Prelude

extern Place → Type = Foo.Place from Foo unfolds to Sub(λ n: ℝ ↦ n = 1)

extern class Action(M: Type, α: Type) → Type = SMul from Init.Prelude

extern act({M: Type}, {α: Type}, self: Action(M, α), a: M, b: α) → α = SMul.smul from Init.Prelude

extern placeAction → Action(ℕ, Place) = Foo.placeAction from Foo

theorem t(w: Place): Val{α := ℝ, p := (λ n: ℝ ↦ n = 1)}(act(2, w)) = Val{α := ℝ, p := (λ n: ℝ ↦ n = 1)}(w)
''');
    expect(text, contains(RegExp(r'\(SMul\.smul .* w : Foo\.Place\)')));
  });

  test("a set's variable that hides an argument is given it (0.154.0)", () {
    // `{S : Presieve X | ∀ Y f, S f}`, for a presieve `S`, which is `∀ ⦃Y⦄, (Y
    // ⟶ X) → Prop`: `S Y f` gave `Y` for the arrow.
    final text = lean('''
extern Presieve(X: Type) → Type(1) = Foo.Presieve from Foo unfolds to ⦃Y: Type⦄ → (f: Y → X) → Prop

theorem t(X: Type, T: Presieve(X)): (T ∈ {S: Presieve(X) | ∀ Y: Type: ∀ f: Y → X: S(f)}) → (∀ Y: Type: ∀ f: Y → X: T(f))
''');
    expect(text, contains('@S Y f'));
    expect(text, contains('@T Y f'));
  });
}
