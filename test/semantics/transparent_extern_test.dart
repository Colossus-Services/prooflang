// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Transparent externs (since 0.65.0): `extern … unfolds to body` states
/// what the Lean constant unfolds to, so ProofLang's checker may unfold it
/// where Lean's does; the Lean backend checks the claim with `rfl`.
void main() {
  // `Function.LeftInverse` and `Function.RightInverse`, as Lean defines
  // them, and a constructor taking a `LeftInverse` proof.
  const inverses = '''
extern LeftInverse({α: Sort(u_1)}, {β: Sort(u_2)}, g: β → α, f: α → β) → Prop = Function.LeftInverse unfolds to ∀ x: α: g(f(x)) = x

extern RightInverse({α: Sort(u_1)}, {β: Sort(u_2)}, g: β → α, f: α → β) → Prop = Function.RightInverse unfolds to LeftInverse(f, g)

extern Pack({α: Sort(u_1)}, {β: Sort(u_2)}, g: β → α, f: α → β, h: LeftInverse(g, f)) → Prop = Pack
''';

  group('syntax', () {
    test('parses, dumps and prints `unfolds to`', () {
      final c = compileOne(inverses);
      expectClean(c);
      final ast = c.graph['M']!.parsed.module;
      final right = ast.declarations.whereType<ExternDecl>().elementAt(1);
      expect(right.unfolding, isNotNull);
      expect(right.fields, contains('unfolding'));
      final printed = const AstPrinter().printModule(ast);
      expect(
        printed,
        contains('= Function.RightInverse unfolds to LeftInverse(f, g)\n'),
      );
      // An opaque extern's dump has no `unfolding` field.
      final pack = ast.declarations.whereType<ExternDecl>().last;
      expect(pack.fields.containsKey('unfolding'), isFalse);
    });

    test('`unfolds` alone ends nothing: it must be followed by `to`', () {
      final c = compileOne('extern F(n ∈ ℕ) → ℕ = F from A.B unfolds n\n');
      expect(c.hasErrors, isTrue);
    });
  });

  group('elaboration', () {
    test('the unfolding is elaborated under the parameters', () {
      final c = compileOne(inverses);
      expectClean(c);
      final right = declNamed(c, 'M', 'RightInverse') as IrExtern;
      // `LeftInverse(f, g)`: f and g are the last two parameters.
      expect(right.value, isA<IrApp>());
      final left = declNamed(c, 'M', 'LeftInverse') as IrExtern;
      expect(left.value, isA<IrQuant>());
      expect((declNamed(c, 'M', 'Pack') as IrExtern).value, isNull);
    });

    test('an unfolding of the wrong type is an error', () {
      final c = compileOne('extern F(n ∈ ℕ) → Prop = F unfolds to n + 1\n');
      expect(c.hasErrors, isTrue);
    });

    test('the hash leaves the unfolding out', () {
      const opaque = 'extern F(n ∈ ℕ) → ℕ = F\n';
      const transparent = 'extern F(n ∈ ℕ) → ℕ = F unfolds to n + 1\n';
      expect(hashOf(transparent, 'F'), hashOf(opaque, 'F'));
    });

    test('the IR JSON has the value only when there is one', () {
      final c = compileOne(inverses);
      final right = declNamed(c, 'M', 'RightInverse');
      final pack = declNamed(c, 'M', 'Pack');
      expect(IrJson.decl(right, null), contains('value'));
      expect(IrJson.decl(pack, null).containsKey('value'), isFalse);
    });
  });

  group('unification', () {
    test('a proof of the unfolded statement is accepted', () {
      // `h` proves `∀ b, up(down(b)) = b`, which is `LeftInverse(up, down)`
      // once that unfolds.
      final c = compileOne('''
$inverses
extern Up(n ∈ ℕ) → ℤ = Up

extern Down(z ∈ ℤ) → ℕ = Down

definition packed(h: (∀ z: ℤ: Up(Down(z)) = z)) → Prop: Pack(Up, Down, h)
''');
      expectClean(c);
    });

    test('a theorem-typed constant (a Π) meets the unfolded `∀`', () {
      // `up_down`'s type is a Π, as an imported theorem's is.
      final c = compileOne('''
$inverses
extern Up({α: Type(s)}, down: α) → List(α) = Up

extern Down({α: Type(s)}, l: List(α)) → α = Down

extern up_down({α: Type(u)}, b: List(α)) → (Up(Down(b)) = b) = up_down

definition packed({α: Type(v)}) → Prop: Pack(Up, Down, up_down)
''');
      expectClean(c);
    });

    test('unfolding chains: RightInverse unfolds to LeftInverse', () {
      final c = compileOne('''
$inverses
extern Up(n ∈ ℕ) → ℤ = Up

extern Down(z ∈ ℤ) → ℕ = Down

definition packed(h: RightInverse(Down, Up)) → Prop: Pack(Up, Down, h)
''');
      expectClean(c);
    });

    test('it unfolds against unsolved implicit arguments', () {
      // `UsePack`'s α, β, g and f are all implicit: `LeftInverse(?g, ?f)`
      // meets `RightInverse(Down, Up)`. Unfolding the spine's partial
      // applications would assign some of them, fail, and so stop the
      // whole application from unfolding.
      final c = compileOne('''
$inverses
extern UsePack({α: Sort(u_1)}, {β: Sort(u_2)}, {g: β → α}, {f: α → β}, h: LeftInverse(g, f)) → Prop = UsePack

extern Up(n ∈ ℕ) → ℤ = Up

extern Down(z ∈ ℤ) → ℕ = Down

definition used(h: RightInverse(Down, Up)) → Prop: UsePack(h)
''');
      expectClean(c);
    });

    test('an opaque extern does not unfold', () {
      final c = compileOne('''
extern LeftInverse({α: Sort(u_1)}, {β: Sort(u_2)}, g: β → α, f: α → β) → Prop = Function.LeftInverse

extern Pack({α: Sort(u_1)}, {β: Sort(u_2)}, g: β → α, f: α → β, h: LeftInverse(g, f)) → Prop = Pack

extern Up(n ∈ ℕ) → ℤ = Up

extern Down(z ∈ ℤ) → ℕ = Down

definition packed(h: (∀ z: ℤ: Up(Down(z)) = z)) → Prop: Pack(Up, Down, h)
''');
      expect(errorCodes(c), contains('PL3001'));
    });

    test("a coercion's dependent result is solved at a parameter", () {
      // `DFunLike.coe`'s `β` is a function of the argument: `?β x`
      // against `α`, with `x` a parameter (a local, not a bound variable).
      final c = compileOne('''
extern class DFunLike(F: Sort(u_1), α: Sort(u_2), β: α → Sort(u_3)) → Sort(max(max(max(1, u_1), u_2), u_3)) = DFunLike

extern DFunLikeCoe({F: Sort(u_1)}, {α: Sort(u_2)}, {β: α → Sort(u_3)}, self: DFunLike(F, α, β), a: F, a': α) → β(a') = DFunLike.coe

extern Equiv(α: Sort(u_1), β: Sort(u_2)) → Sort(max(max(1, u_1), u_2)) = Equiv

extern EquivRefl(α: Sort(u_1)) → Equiv(α, α) = Equiv.refl

theorem refl_apply(α: Sort(u), x: α): (DFunLikeCoe(EquivRefl(α), x): α) = x
''');
      expectClean(c);
      final t = declNamed(c, 'M', 'refl_apply') as IrTheorem;
      // The solution is `λ x: α ↦ α`, typed as Lean's is.
      final (_, args) = appSpine((t.statement as IrBinary).left);
      expect(args[2], isA<IrLam>());
      expect((args[2] as IrLam).binder.type, isA<IrBVar>());
    });
  });

  test('the generated Lean checks the unfolding with rfl', () {
    final c = compileOne(inverses);
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(
      lean,
      contains(
        '    (Function.RightInverse g f : Prop) = (Function.LeftInverse f g) '
        ':=\n  rfl',
      ),
    );
    // An opaque extern has only its type check.
    expect(RegExp(r'Pack g f h : Prop\) =').hasMatch(lean), isFalse);
  });

  test('a connective at the top of the unfolding is parenthesized', () {
    // Unparenthesized, `X a b = a ∧ ¬b ∨ b ∧ ¬a` would be Lean's
    // `(X a b = a ∧ ¬b) ∨ b ∧ ¬a` (Mathlib's `Xor` failed so).
    final c = compileOne(
      'extern Xor(a: Prop, b: Prop) → Prop = Xor unfolds to '
      'a ∧ ¬b ∨ b ∧ ¬a\n',
    );
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(lean, contains('(Xor a b : Prop) = ((a ∧ (¬b)) ∨ (b ∧ (¬a))) :='));
  });
}
