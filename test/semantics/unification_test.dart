// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// What the front end's unifier solves since 0.52.0, which imported Mathlib
/// statements need: a dependent implicit argument (a Miller pattern), and a
/// universe-polymorphic constant used at another level.
void main() {
  const swap =
      'extern FunctionSwap({α: Sort(u₁)}, {β: Sort(u₂)}, '
      '{φ: α → β → Sort(u₃)}, f: (x: α) → (y: β) → φ(x, y), y: β, a: α) '
      '→ φ(a, y) = Function.swap from Mathlib.Logic.Function.Defs\n';

  test('a dependent implicit argument solved by pattern unification', () {
    // `φ(x, y) =?= Prop` from `r: α → α → Prop`: φ is `λ x y, Prop`.
    final c = compileOne(
      '${swap}theorem t(α: Type, r: α → α → Prop, a, b ∈ α, '
      'h: FunctionSwap(r, a, b)): r(b, a)\n',
    );
    expectClean(c);
  });

  test('the solution is typed as Lean\'s, so the hash matches', () {
    // The solved `φ` is in the elaborated term: its λ binders take the
    // types of the variables it abstracts (`α`, not a hole).
    final c = compileOne(
      '${swap}definition s(α: Type, r: α → α → Prop) → α → α → Prop: '
      'FunctionSwap(r)\n',
    );
    expectClean(c);
    final d = moduleNamed(c, 'M').decls.whereType<IrDefinition>().single.value;
    var holes = 0;
    visitTerm(d, (t, _) {
      if (t is IrLam && t.binder.type is IrHole) holes++;
    });
    expect(holes, 0);
  });

  test('a universe-polymorphic constant at another level', () {
    // `Setoid(α: Sort(u))` at `α: Type(v)`: Lean instantiates `u`.
    final c = compileOne(
      'extern Setoid(α: Sort(u)) → Sort(max(1, u)) = Setoid from Init.Core\n'
      'definition s(α: Type(v)) → Type(v): Setoid(α)\n',
    );
    expect(errorCodes(c).where((e) => e == TypeCodes.typeMismatch.id), isEmpty);
  });

  test('a flexible level is never Prop when it is at least 1', () {
    // `Setoid(α)` is in `Sort(max(1, u))`: no `Prop`, as Lean says.
    final c = compileOne(
      'extern Setoid(α: Sort(u)) → Sort(max(1, u)) = Setoid from Init.Core\n'
      'definition s(α: Type) → Prop: Setoid(α)\n',
    );
    expect(errorCodes(c), isNotEmpty);
  });

  test('a used constant\'s universe variable never reaches the IR', () {
    // `Id(Setoid)` solves `β` to Setoid's own type, whose universe
    // ProofLang cannot name here: an error, not a stray `?u` in the hash.
    final c = compileOne(
      'extern Setoid(α: Sort(u)) → Sort(max(1, u)) = Setoid from Init.Core\n'
      'extern Id({β: Sort(v)}, x: β) → β = id from Init.Prelude\n'
      'theorem t: Id(Setoid) = Id(Setoid)\n',
    );
    final m = moduleNamed(c, 'M');
    for (final d in m.decls) {
      expect('${IrJson.decl(d, null)}', isNot(contains('?')));
    }
  });

  test('a numeral with a decimal defaults to ℝ, not the decimal to ℕ', () {
    // Since 0.54.0 a numeral's type defaults through what it was unified
    // with; decimals go first, so `1 + 0.5` is at ℝ.
    final c = compileOne('theorem t: 1 + 0.5 = 1.5\n');
    final t = moduleNamed(c, 'M').decls.whereType<IrTheorem>().single;
    final types = <IrTerm>[];
    visitTerm(t.statement, (x, _) {
      if (x is IrNatLit) types.add(x.type);
      if (x is IrDecLit) types.add(x.type);
    });
    expect(types, isNotEmpty);
    expect(types.every((ty) => ty == Prelude.real.term), isTrue);
  });

  test('a prelude class at any universe (0.57.0)', () {
    // `Preorder(α)` at `α: Type(u)`: Mathlib's classes are polymorphic.
    final c = compileOne('theorem t(α: Type(u), h: Preorder(α)): true\n');
    expectClean(c);
  });

  test('a prelude class beside a declaration\'s own universe (0.57.0)', () {
    // The class's own `u` is flexible: neither the declaration's `u` (at
    // another type) nor another level name clashes with it.
    expectClean(
      compileOne('theorem t(γ: Type(u), α: Type, h: Preorder(α)): true\n'),
    );
    expectClean(
      compileOne(
        'theorem t(α: Type(u), β: Type(v), h: LinearOrder(β)): true\n',
      ),
    );
  });

  test('`Set` and `Finset` at any universe (0.60.0)', () {
    // Mathlib's `MonotoneOn … (s : Set α)` at `α : Type u`: `Type → Type`
    // before, a mismatch.
    expectClean(
      compileOne(
        'theorem t(α: Type(u), s: Set(α), f: Finset(α)): ∀ x ∈ s: x ∈ s\n',
      ),
    );
    // Their functions too: `card`, a filter, an image and a big operator.
    expectClean(
      compileOne(
        'theorem u(α: Type(u), s: Finset(α)): card({x ∈ s | x = x}) ≥ 0\n'
        'theorem v(α: Type(u), f: α → α, s: Finset(α)): '
        'card({f(x) | x ∈ s}) ≥ 0\n'
        'theorem w(α: Type(u), s: Finset(α)): ∑ x ∈ s: 1 ≥ 0\n',
      ),
    );
    // At `Type` as before.
    expectClean(compileOne('theorem t(s: Set(ℕ)): ∀ x ∈ s: x ∈ s\n'));
  });

  test('an instance argument after the explicit ones is filled (0.57.0)', () {
    // `IsLow(α)`: its `[Preorder(α)]` comes after `α`, as Lean fills it.
    final c = compileOne(
      'extern IsLow(α: Type, i: Preorder(α)) → Prop = IsLow from M\n'
      'theorem t(α: Type, h: Preorder(α), p: IsLow(α)): IsLow(α)\n',
    );
    expect(
      errorCodes(c).where((e) => e != TypeCodes.deferredToLean.id),
      isEmpty,
    );
  });

  test('implicit arguments after the explicit ones are filled (0.57.0)', () {
    // `R(α)`: its `{β}` and `[Preorder(β)]` follow `α`; Lean fills both.
    final c = compileOne(
      'extern R(α: Type, {β: Type}, i: Preorder(β)) → Prop = R from M\n'
      'theorem t(α: Type, p: R(α)): R(α)\n',
    );
    expect(
      errorCodes(c).where((e) => e != TypeCodes.deferredToLean.id),
      isEmpty,
    );
  });

  test('a mismatch that is not about levels is still one', () {
    final c = compileOne(
      'extern Setoid(α: Sort(u)) → Sort(max(1, u)) = Setoid from Init.Core\n'
      'definition s(n ∈ ℕ) → Prop: Setoid(n)\n',
    );
    expect(errorCodes(c), contains(TypeCodes.typeMismatch.id));
  });
}
