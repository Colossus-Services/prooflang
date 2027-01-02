// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// An implicit argument no explicit one tells Lean is written, `@f m a`
/// (since 0.136.0): Lean's own elaborator needs the expected type for it,
/// which two sides of an equation do not give each other.
void main() {
  /// The generated Lean of theorem `t` of [source], which must compile.
  String leanOf(String source) {
    final c = compileOne('import lean Foo.Defs\n\n$source');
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

  test('one that only the result mentions', () {
    // `AddEquiv.mapMatrix`'s `m`.
    final lean = leanOf('''
extern Box(m: Type, α: Type) → Type = Foo.Box from Foo.Defs

extern boxed({m: Type}, {α: Type}, a: α) → Box(m, α) = Foo.boxed from Foo.Defs

theorem t(m: Type, a: ℕ, b: ℕ): boxed{m := m}(a) = boxed{m := m}(b)
''');
    expect(lean, contains('@Foo.boxed m ℕ a = @Foo.boxed m ℕ b'));
  });

  test('not one an argument tells, directly or through another', () {
    final lean = leanOf('''
extern Fine({α: Type}, {β: Type}, f: α → β) → Prop = Foo.Fine from Foo.Defs

extern through({α: Type}, {β: Type}, {f: α → β}, h: Fine(f), a: α) → β = Foo.through from Foo.Defs

theorem t(f: ℕ → ℤ, h: Fine(f), a: ℕ): through(h, a) = f(a)
''');
    expect(lean, contains('Foo.through h a = f a'));
  });

  test('nor one an instance at a told type outputs', () {
    // `DFunLike.coe`'s `α`, from `[DFunLike F α β]` and `f : F`.
    final lean = leanOf('''
extern class Fun(F: Type, α: outParam(Type)) → Type = Foo.Fun from Foo.Defs

extern at({F: Type}, {α: outParam(Type)}, self: Fun(F, α), f: F) → α = Foo.at from Foo.Defs

theorem t(F: Type, α: Type, i: Fun(F, α), f: F): at(f) = at(f)
''');
    expect(lean, isNot(contains('@Foo.at')));
  });

  test('but one only an instance mentions, at nothing told', () {
    // `[Fintype m]` tells no `m`: search needs it known.
    final lean = leanOf('''
extern Box(m: Type, α: Type) → Type = Foo.Box from Foo.Defs

extern boxed({m: Type}, {α: Type}, i: Fintype(m), a: α) → Box(m, α) = Foo.boxed from Foo.Defs

theorem t(m: Type, i: Fintype(m), a: ℕ, b: ℕ): boxed{m := m}(a) = boxed{m := m}(b)
''');
    expect(lean, contains('@Foo.boxed m ℕ _ a = @Foo.boxed m ℕ _ b'));
  });

  test('and one only a family of proofs mentions (0.162.0)', () {
    // `Functor.lanUnit`'s `H`, by `[∀ F : C ⥤ H, HasLeftKanExtension L F]`: a
    // `∀`, where a family of data is a Π.
    final lean = leanOf('''
extern class Good(m: Type, α: Type) → Prop = Foo.Good from Foo.Defs

extern Box(m: Type, α: Type) → Type = Foo.Box from Foo.Defs

extern boxed({m: Type}, {α: Type}, i: (∀ n: ℕ: Good(m, α)), a: α) → Box(m, α) = Foo.boxed from Foo.Defs

theorem t(m: Type, i: (∀ n: ℕ: Good(m, ℕ)), a: ℕ, b: ℕ): boxed{m := m}(a) = boxed{m := m}(b)
''');
    expect(lean, contains('@Foo.boxed m ℕ _ a = @Foo.boxed m ℕ _ b'));
  });
}
