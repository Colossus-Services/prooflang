// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// What the checker reads as Lean does since 0.73.0: a hypothesis whose
/// type unfolds to a function's is applied (`h: Surjective(f)` to `y`), a
/// prelude entry with Lean's definition unfolds (`Surjective`,
/// `Bijective`), a Π over a local type is at that type's universe, and
/// sort levels compare up to the order of their `max` operands.
void main() {
  group('a hypothesis whose type unfolds to a function', () {
    test('Surjective, applied', () {
      // `h(y)`: Lean's `h y`, of `∀ b, ∃ a, f a = b`.
      final c = compileOne(
        'definition w(α: Type, β: Type, f: α → β, h: Surjective(f), y: β) → '
        '(∃ x: α: f(x) = y): h(y)\n',
      );
      expectClean(c);
      // The IR validator applies it as the elaborator does.
      final env = c.environment;
      final validator = IrValidator(
        typeOf: (ref) => env[ref]?.type,
        structureOf: env.structure,
        unfoldingOf: env.unfolding,
        definitionUnfoldingOf: env.definitionUnfolding,
      );
      for (final m in c.elaboration.modules) {
        expect(validator.validateModule(m), isEmpty, reason: m.name);
      }
    });

    test('a hypothesis stated as a ∀ or → applies too (since 0.79.0)', () {
      // Propositions as types, as Lean has them: `h: ∀ x: P(x)` applied to
      // `a` is `P(a)`, `k: p → q` to `hp` is `q` (no function until
      // 0.78.0, unless its type unfolded to one).
      final c = compileOne(
        'definition d(α: Type, P: α → Prop, h: ∀ x: α: P(x), a: α) → P(a): '
        'h(a)\n'
        'definition e(p: Prop, q: Prop, k: p → q, hp: p) → q: k(hp)\n'
        'definition f(α: Type, P: α → Prop, h: ∀ ⦃x: α⦄: P(x) → P(x), '
        'a: α, ha: P(a)) → P(a): h(ha)\n',
      );
      expectClean(c);
      // And the IR validator applies them as the elaborator does.
      final env = c.environment;
      final validator = IrValidator(
        typeOf: (ref) => env[ref]?.type,
        structureOf: env.structure,
        unfoldingOf: env.unfolding,
        definitionUnfoldingOf: env.definitionUnfolding,
      );
      for (final m in c.elaboration.modules) {
        expect(validator.validateModule(m), isEmpty, reason: m.name);
      }
    });

    test('a bare ∀ hypothesis stays a proposition', () {
      // Not applied: `h` alone is `∀ ⦃x: α⦄: …`, its strict binder kept.
      final c = compileOne(
        'definition g(α: Type, P: α → Prop, h: ∀ ⦃x: α⦄: P(x) → P(x)) → '
        '(∀ ⦃x: α⦄: P(x) → P(x)): h\n',
      );
      expectClean(c);
    });

    test('a transparent extern, applied', () {
      // `DecidableRel(r)`, as imported: `(a b) → Decidable(r(a, b))`.
      final c = compileOne(
        'extern Decidable(p: Prop) → Type = Decidable\n'
        '\n'
        'extern class DecidableRel({α: Sort(u)}, r: α → α → Prop) → '
        'Sort(max(1, u)) = DecidableRel unfolds to (a: α) → (b: α) → '
        'Decidable(r(a, b))\n'
        '\n'
        'definition d({α: Type}, r: α → α → Prop, H: DecidableRel(r), a: α) '
        '→ Decidable(r(a, a)): H(a, a)\n',
      );
      expectClean(c);
    });

    // `Injective` unfolds since 0.94.0, to Lean's `∀ ⦃a₁ a₂⦄, f a₁ = f a₂
    // → a₁ = a₂` (opaque before, when ProofLang had no strict-implicit
    // binders).
    test('Injective applies to a proof of equal images', () {
      final c = compileOne(
        'theorem t(α: Type, β: Type, f: α → β, h: Injective(f), x: α, '
        'y: α, e: f(x) = f(y), g: (m: x = y) → ℕ): g(h(e)) = 0\n',
      );
      expectClean(c);
    });

    test('Injective applied to a point is a type mismatch, as in Lean', () {
      // `h x`: `x` is no proof of `f ?a₁ = f ?a₂`.
      final c = compileOne(
        'definition d(α: Type, β: Type, f: α → β, h: Injective(f), x: α) → '
        'Prop: h(x)\n',
      );
      expect(c.hasErrors, isTrue);
    });
  });

  test('Bijective is Injective ∧ Surjective', () {
    // `And.right hf` (`leftInverse_surjInv`'s shape): `?a ∧ ?b` against
    // `Bijective(f)` unifies through the unfolding.
    final c = compileOne(
      'extern AndRight({a: Prop}, {b: Prop}, h: a ∧ b) → b = And.right\n'
      '\n'
      'definition s(α: Type, β: Type, f: α → β, hf: Bijective(f)) → '
      'Surjective(f): AndRight(hf)\n',
    );
    expectClean(c);
  });

  test('a family approximated is the other side as written (0.74.0)', () {
    // `toDual_sup`'s `(⇑toDual (a ⊔ b) : αᵒᵈ)`: `?β (f a)` against
    // `Dual(α)`, which unfolds to `α`. Lean's family is `λ _ ↦ Dual(α)`;
    // unfolding first gave `λ _ ↦ α`.
    final c = compileOne(
      'extern Dual(α: Type) → Type = OrderDual unfolds to α\n'
      '\n'
      'extern Apply({F: Type}, {α: Type}, {β: α → Type}, e: F, a: α) → '
      'β(a) = DFunLike.coe\n'
      '\n'
      'theorem t(α: Type, F: Type, e: F, f: α → α, a: α): '
      '(Apply(e, f(a)): Dual(α)) = (Apply(e, f(a)): Dual(α))\n',
    );
    expectClean(c);
    final t = declNamed(c, 'M', 't') as IrTheorem;
    IrTerm? family;
    visitTerm(t.statement, (x, _) {
      final (head, args) = appSpine(x);
      if (head is IrConst && head.ref.name == 'Apply' && args.length > 2) {
        family ??= args[2];
      }
    });
    final lam = family as IrLam;
    final (bodyHead, _) = appSpine(lam.body);
    expect(bodyHead, isA<IrConst>().having((h) => h.ref.name, 'name', 'Dual'));
  });

  group('universes', () {
    test('a Π over a local type is at its universe', () {
      // `(a: α) → Decidable(…)` with `α: Type(u)`: `Sort(max(1, u + 1))`,
      // the sort the extern declares, not `Type`.
      final c = compileOne(
        'extern class LE(α: Type(u)) → Type(u) = LE\n'
        '\n'
        'extern Decidable(p: Prop) → Type = Decidable\n'
        '\n'
        'extern class DecidableLE(α: Type(u), a: LE(α)) → '
        'Sort(max(1, u + 1)) = DecidableLE unfolds to (a\': α) → (b: α) → '
        'Decidable(a\' ≤ b)\n',
      );
      expectClean(c);
    });

    test('of a member of a family that is one only unfolded (0.154.0)', () {
      // `α(i)` for `α : TypeVec.{u} n`, which is `Fin2 n → Type u`: at
      // `Type(u)`, so the arrow is at `Sort(max(u + 1, v + 1))`.
      final c = compileOne(
        'extern Index(n ∈ ℕ) → Type = Fin2\n'
        '\n'
        'extern Vec.{u}(n ∈ ℕ) → Type(u + 1) = TypeVec unfolds to '
        '(x: Index(n)) → Type(u)\n'
        '\n'
        'extern Arrow({n: ℕ}, α: Vec.{u}(n), β: Vec.{v}(n)) → '
        'Sort(max(u + 1, v + 1)) = TypeVec.Arrow unfolds to '
        '(i: Index(n)) → (x: α(i)) → β(i)\n'
        '\n'
        'theorem t(n ∈ ℕ, α: Vec.{u}(n), β: Vec.{v}(n), f: Arrow(α, β), '
        'i: Index(n), x: α(i)): f(i, x) = f(i, x)\n',
      );
      expectClean(c);
    });

    test('max operands in any order', () {
      // Computed binder by binder as `max(max(1, v), u)`, declared as
      // `max(max(1, u), v)`.
      final c = compileOne(
        'extern Decidable(p: Prop) → Type = Decidable\n'
        '\n'
        'extern class DecidableRel({α: Sort(u)}, {β: Sort(v)}, '
        'r: α → β → Prop) → Sort(max(max(1, u), v)) = DecidableRel '
        'unfolds to (a: α) → (b: β) → Decidable(r(a, b))\n',
      );
      expectClean(c);
    });

    test('levels fold and compare as max is associative and commutative', () {
      const u = LevelParam('u');
      const v = LevelParam('v');
      final m = IrLevel.max(IrLevel.one, u.succ());
      expect(IrLevel.max(m, u.succ()), m);
      expect(
        IrLevel.equivalent(
          IrLevel.max(IrLevel.max(IrLevel.one, v), u),
          IrLevel.max(IrLevel.max(IrLevel.one, u), v),
        ),
        isTrue,
      );
      expect(IrLevel.equivalent(u, v), isFalse);
      expect(IrLevel.equivalent(IrLevel.max(u, v), u), isFalse);
    });
  });
}
