// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Families of over-applied functions as Lean's (since 0.97.0): a coercion
/// of an equivalence takes its family from `Equiv`'s instance; a family
/// not known yet, applied further, is a dependent function's, solved as a
/// pattern over local arguments; and `e.symm.symm` meets `e`.
void main() {
  /// The arguments of the first application of [name] in the statement of
  /// theorem `t` of [c].
  List<IrTerm> argsOf(Compilation c, String name) {
    final t = declNamed(c, 'M', 't') as IrTheorem;
    List<IrTerm>? found;
    visitTerm(t.statement, (x, _) {
      if (found != null) return;
      final (head, args) = appSpine(x);
      if (head is IrConst && head.ref.name == name) found = args;
    });
    return found!;
  }

  const p = IrPrinter();

  // Lean's constants, as an import declares them.
  const decls = '''
extern Equiv(α: Sort(u), β: Sort(v)) → Sort(max(max(1, u), v)) = Equiv

extern class DFunLike(F: Sort(u), α: Sort(v), β: (a: α) → Sort(w)) → Sort(max(max(max(1, u), v), w)) = DFunLike

extern class EquivLike(E: Sort(u), α: Sort(v), β: Sort(w)) → Sort(max(max(max(1, u), v), w)) = EquivLike

extern DFunLikeCoe({F: Sort(u)}, {α: Sort(v)}, {β: (a: α) → Sort(w)}, self: DFunLike(F, α, β), e: F, x: α) → β(x) = DFunLike.coe

extern EquivLikeToFunLike({E: Sort(u)}, {α: Sort(v)}, {β: Sort(w)}, self: EquivLike(E, α, β)) → DFunLike(E, α, λ _: α ↦ β) = EquivLike.toFunLike

extern EquivInstEquivLike({α: Sort(u)}, {β: Sort(v)}) → EquivLike(Equiv(α, β), α, β) = Equiv.instEquivLike

extern EquivSymm({α: Sort(u)}, {β: Sort(v)}, e: Equiv(α, β)) → Equiv(β, α) = Equiv.symm
''';

  group('a coercion of a bundled map', () {
    test('takes its family from the instance, applied further', () {
      // `⇑e a (g b) : Z(g(b))`, `e: α ≃ ((b: β) → Z(b))`: the family is
      // `λ _ ↦ (b: β) → Z(b)`, as `Equiv`'s instance gives it, not `β →
      // Z(g(b))` from the argument `g(b)` (no local variable).
      final c = compileOne('''
$decls
theorem t(α: Type, β: Type, Z: β → Type, e: Equiv(α, (b: β) → Z(b)), g: β → β, a: α, b: β, k: (z: Z(g(b))) → ℕ): k(DFunLikeCoe(e, a, g(b))) = 0
''');
      expectClean(c);
      expect(p.term(argsOf(c, 'DFunLikeCoe')[2]), contains('(b: β) → Z(b)'));
    });

    test('of another structure than Equiv takes its family from the '
        'instance too (0.98.0)', () {
      // `Function.Embedding`'s `FunLike (α ↪ β) α β`, as `Equiv`'s: `⇑f a
      // (g b)`'s family is `λ _ ↦ (b: β) → Z(b)`.
      final c = compileOne('''
$decls
extern Embedding(α: Type, β: Type) → Type = Function.Embedding

theorem t(α: Type, β: Type, Z: β → Type, f: Embedding(α, (b: β) → Z(b)), g: β → β, a: α, b: β, k: (z: Z(g(b))) → ℕ): k(DFunLikeCoe(f, a, g(b))) = 0
''');
      expectClean(c);
      expect(p.term(argsOf(c, 'DFunLikeCoe')[2]), contains('(b: β) → Z(b)'));
    });

    test('of an extern stating other parameters than Lean\'s is not read '
        'by position', () {
      // `RelHom(r, s)`, its implicit `α`, `β` left out: `r` is no domain.
      // Read by position, `α := r` and the family `λ _ ↦ s` would not
      // check; left to unification, it is `a`'s type and `k`'s.
      final c = compileOne('''
$decls
extern RelHom(r: ℕ → ℕ → Prop, s: ℕ → ℕ → Prop) → Type = RelHom

theorem t(r: ℕ → ℕ → Prop, s: ℕ → ℕ → Prop, f: RelHom(r, s), a: ℕ, k: (z: ℕ) → ℕ): k(DFunLikeCoe(f, a)) = 0
''');
      expectClean(c);
    });

    test('meets an equivalence inverted twice as itself', () {
      // Lean's `Equiv.symm_symm` is `rfl`.
      expectClean(
        compileOne('''
$decls
theorem t(α: Type, e: Equiv(α, α), s: Set(α), x: α, h: DFunLikeCoe(EquivSymm(EquivSymm(e)), x) ∈ s, g: (m: DFunLikeCoe(e, x) ∈ s) → ℕ): g(h) = 0
'''),
      );
    });

    test('an equivalence inverted once does not', () {
      final c = compileOne('''
$decls
theorem t(α: Type, e: Equiv(α, α), s: Set(α), x: α, h: DFunLikeCoe(EquivSymm(e), x) ∈ s, g: (m: DFunLikeCoe(e, x) ∈ s) → ℕ): g(h) = 0
''');
      expect(c.hasErrors, isTrue);
    });

    group('of a forgetful map\'s image (0.99.0)', () {
      // `Equiv.toEmbedding` and an embedding type, as an import declares
      // them; `Equiv.coe_toEmbedding` is `rfl`.
      const forgetful =
          '''
$decls
extern Embedding(α: Sort(u), β: Sort(v)) → Sort(max(max(1, u), v)) = Function.Embedding

extern EquivToEmbedding({α: Sort(u)}, {β: Sort(v)}, f: Equiv(α, β)) → Embedding(α, β) = Equiv.toEmbedding
''';

      test('meets the coercion of its argument', () {
        // `h: ⇑e x ∈ s` where `⇑e.toEmbedding x ∈ s` is expected.
        expectClean(
          compileOne('''
$forgetful
theorem t(α: Type, e: Equiv(α, α), s: Set(α), x: α, h: DFunLikeCoe(e, x) ∈ s, g: (m: DFunLikeCoe(EquivToEmbedding(e), x) ∈ s) → ℕ): g(h) = 0
'''),
        );
      });

      test('is no map of another structure for an unknown one', () {
        // `?e: Equiv(α, α)` against `⇑(f.toRelEmbedding) x`, `f` a
        // `RelIso`: stripped, `f` would fill an `Equiv` slot (Lean wants
        // `f.toEquiv`). Refused.
        final c = compileOne('''
$forgetful
extern RelIso({α: Type}, {β: Type}, r: α → α → Prop, s: β → β → Prop) → Type = RelIso

extern RelEmbedding({α: Type}, {β: Type}, r: α → α → Prop, s: β → β → Prop) → Type = RelEmbedding

extern RelIsoToRelEmbedding({α: Type}, {β: Type}, {r: α → α → Prop}, {s: β → β → Prop}, f: RelIso(r, s)) → RelEmbedding(r, s) = RelIso.toRelEmbedding

theorem t(α: Type, r: α → α → Prop, f: RelIso(r, r), s: Set(α), x: α, h: DFunLikeCoe(RelIsoToRelEmbedding(f), x) ∈ s, g: {e: Equiv(α, α)} → (m: DFunLikeCoe(e, x) ∈ s) → ℕ): g(h) = 0
''');
        expect(c.hasErrors, isTrue);
      });

      test('of another map does not', () {
        final c = compileOne('''
$forgetful
theorem t(α: Type, e: Equiv(α, α), e': Equiv(α, α), s: Set(α), x: α, h: DFunLikeCoe(e', x) ∈ s, g: (m: DFunLikeCoe(EquivToEmbedding(e), x) ∈ s) → ℕ): g(h) = 0
''');
        expect(c.hasErrors, isTrue);
      });
    });
  });

  group('a family not known yet, applied further', () {
    // `Pick`'s result is its family `β` at `x`, which no instance gives.
    const pick =
        'extern Pick({α: Type}, {β: (a: α) → Type}, x: α) → β(x) = Pick\n';

    test('is a dependent function, solved as a pattern over locals', () {
      // `Pick(x, y, z) : φ(z, y)`: `?C(x, y, z) =?= φ(z, y)`, so `β := λ
      // x ↦ (y': γ) → (z': γ) → φ(z', y')`. Before, `γ → γ → φ(z, y)`,
      // the arguments' own variables in the family.
      final c = compileOne('''
$pick
theorem t(α: Type, γ: Type, φ: γ → γ → Type, x: α, y: γ, z: γ, k: (w: φ(z, y)) → ℕ): k(Pick(x, y, z)) = 0
''');
      expectClean(c);
      final family = p.term(argsOf(c, 'Pick')[1]);
      expect(family, isNot(contains('φ(z, y)')));
      expect(family, contains('→ φ('));
    });

    test('at an argument that is no local, does not depend on it', () {
      // `Pick(x, f(y)) : ψ(f(y))`: `?C(x, f(y))` is no pattern; the
      // codomain drops the argument, `?D(x) =?= ψ(f(y))`.
      expectClean(
        compileOne('''
$pick
theorem t(α: Type, γ: Type, ψ: γ → Type, f: γ → γ, x: α, y: γ, k: (w: ψ(f(y))) → ℕ): k(Pick(x, f(y))) = 0
'''),
      );
    });

    test('at a family argument that is no local, depends on the new one '
        'alone', () {
      // `Pick(g(x), …)`: `?β(g(x))` is no pattern, so the function is `(x:
      // ?A) → ?C(x)`, not over `g(x)` (whose untyped metavariables nothing
      // solved: "'y' has type γ, but ?A(g(x)) is expected").
      for (final argument in ['y', 'f(y)']) {
        expectClean(
          compileOne('''
$pick
theorem t(α: Type, γ: Type, ψ: γ → Type, f: γ → γ, g: α → α, x: α, y: γ, k: (w: ψ($argument)) → ℕ): k(Pick(g(x), $argument)) = 0
'''),
        );
      }
    });
  });
}
