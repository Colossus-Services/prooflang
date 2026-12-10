// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Reductions Lean's `whnf` makes (since 0.100.0): a projection whose
/// structure value is itself a projection of a constructor; the prelude's
/// pair projections at a pair; and the coercion of an equivalence written
/// out (`Equiv.mk`, an extern's unfolding) as its `toFun` or, inverted, its
/// `invFun`. And an ascription's term at the type it states.
void main() {
  // Lean's `Sigma`, its constructor and projections, as an import declares
  // them.
  const sigma = '''
extern Sigma({α: Type(u)}, β: α → Type(v)) → Sort(max(u + 1, v + 1)) = Sigma from Init.Core

extern SigmaMk({α: Type(u)}, {β: α → Type(v)}, fst: α, snd: β(fst)) → Sigma(β) = Sigma.mk from Init.Core

extern SigmaFst({α: Type(u)}, {β: α → Type(v)}, self: Sigma(β)) → α = Sigma.fst from Init.Core projects field 1 of SigmaMk

extern SigmaSnd({α: Type(u)}, {β: α → Type(v)}, self: Sigma(β)) → β(SigmaFst(self)) = Sigma.snd from Init.Core projects field 2 of SigmaMk
''';

  group('a projection of a projection of a constructor', () {
    // `⟨a, ⟨b, c⟩⟩.2.1`, at a non-dependent pair of pairs.
    const nested =
        'SigmaFst(SigmaSnd((SigmaMk(a, (SigmaMk(b, c): Sigma((λ y: β ↦ γ)))): '
        'Sigma((λ x: α ↦ Sigma((λ y: β ↦ γ)))))))';

    test('is the inner field', () {
      expectClean(
        compileOne('''
$sigma
theorem t(α: Type, β: Type, γ: Type, a: α, b: β, c: γ, h: $nested = $nested, k: (m: $nested = b) → ℕ): k(h) = 0
'''),
      );
    });

    test('hashes as the inner field', () {
      expect(
        hashOf('''
$sigma
theorem t(α: Type, β: Type, γ: Type, a: α, b: β, c: γ): $nested = b
''', 't'),
        hashOf('''
$sigma
theorem t(α: Type, β: Type, γ: Type, a: α, b: β, c: γ): b = b
''', 't'),
      );
    });

    test('at another field is not', () {
      final c = compileOne(
        '''
$sigma
theorem t(α: Type, β: Type, γ: Type, a: α, b: β, c: β, h: $nested = $nested, k: (m: $nested = c) → ℕ): k(h) = 0
'''
            .replaceAll(': γ', ': β')
            .replaceAll('↦ γ', '↦ β'),
      );
      expect(c.hasErrors, isTrue);
    });
  });

  // Lean's `Prod.mk`, as an import declares it: the prelude's `p.1` and
  // `p.2` are `Prod.fst` and `Prod.snd`.
  const prodMk = '''
extern ProdMk({α: Type(u)}, {β: Type(v)}, fst: α, snd: β) → α × β = Prod.mk from Init.Prelude
''';

  group("the prelude's pair projections", () {
    test("at Lean's Prod.mk are its components", () {
      expectClean(
        compileOne('''
$prodMk
theorem t(a: ℕ, b: ℤ, h: ProdMk(a, b).1 = ProdMk(a, b).1, k: (m: ProdMk(a, b).1 = a) → ℕ, h2: ProdMk(a, b).2 = ProdMk(a, b).2, k2: (m: ProdMk(a, b).2 = b) → ℕ): k(h) + k2(h2) = 0
'''),
      );
    });

    test('at a pair literal are its components', () {
      expectClean(
        compileOne('''
theorem t(a: ℕ, b: ℤ, h: (a, b).1 = (a, b).1, k: (m: (a, b).1 = a) → ℕ): k(h) = 0
'''),
      );
    });

    test('at a constructor of another name are not', () {
      final c = compileOne('''
extern Pair({α: Type(u)}, {β: Type(v)}, fst: α, snd: β) → α × β = Other.mk

theorem t(a: ℕ, b: ℕ, h: Pair(a, b).1 = Pair(a, b).1, k: (m: Pair(a, b).1 = b) → ℕ): k(h) = 0
''');
      expect(c.hasErrors, isTrue);
    });
  });

  // Lean's `Equiv` and its coercion, as an import declares them, with an
  // equivalence written out: `swap` exchanges a pair's components (its
  // inverse is the same function); its proofs are opaque theorems, as the
  // auxiliary ones Lean abstracts (`…._proof_1`).
  const equiv = '''
extern Equiv(α: Sort(u), β: Sort(v)) → Sort(max(max(1, u), v)) = Equiv

extern class DFunLike(F: Sort(u), α: Sort(v), β: (a: α) → Sort(w)) → Sort(max(max(max(1, u), v), w)) = DFunLike

extern class EquivLike(E: Sort(u), α: Sort(v), β: Sort(w)) → Sort(max(max(max(1, u), v), w)) = EquivLike

extern DFunLikeCoe({F: Sort(u)}, {α: Sort(v)}, {β: (a: α) → Sort(w)}, self: DFunLike(F, α, β), e: F, x: α) → β(x) = DFunLike.coe

extern EquivLikeToFunLike({E: Sort(u)}, {α: Sort(v)}, {β: Sort(w)}, self: EquivLike(E, α, β)) → DFunLike(E, α, λ _: α ↦ β) = EquivLike.toFunLike

extern EquivInstEquivLike({α: Sort(u)}, {β: Sort(v)}) → EquivLike(Equiv(α, β), α, β) = Equiv.instEquivLike

extern EquivSymm({α: Sort(u)}, {β: Sort(v)}, e: Equiv(α, β)) → Equiv(β, α) = Equiv.symm

extern Inverse({α: Sort(u)}, {β: Sort(v)}, g: β → α, f: α → β) → Prop = Function.LeftInverse

extern EquivMk({α: Sort(u)}, {β: Sort(v)}, toFun: α → β, invFun: β → α, left_inv: Inverse(invFun, toFun), right_inv: Inverse(toFun, invFun)) → Equiv(α, β) = Equiv.mk

extern SwapProof(α: Type) → Inverse((λ p: α × α ↦ (p.2, p.1)), (λ p: α × α ↦ (p.2, p.1))) = Swap._proof_1
''';
  const swap =
      'extern Swap(α: Type) → Equiv(α × α, α × α) = Swap unfolds to '
      'EquivMk((λ p: α × α ↦ (p.2, p.1)), (λ p: α × α ↦ (p.2, p.1)), '
      'SwapProof(α), SwapProof(α))\n';

  group('the coercion of an equivalence written out', () {
    test('is its function applied', () {
      expectClean(
        compileOne('''
$equiv
$swap
theorem t(α: Type, a: α, b: α, h: DFunLikeCoe(Swap(α), (a, b)) = DFunLikeCoe(Swap(α), (a, b)), k: (m: DFunLikeCoe(Swap(α), (a, b)) = (b, a)) → ℕ): k(h) = 0
'''),
      );
    });

    test('inverted is its inverse applied, twice its function', () {
      for (final e in ['EquivSymm(Swap(α))', 'EquivSymm(EquivSymm(Swap(α)))']) {
        final c = compileOne('''
$equiv
$swap
theorem t(α: Type, a: α, b: α, h: DFunLikeCoe($e, (a, b)) = DFunLikeCoe($e, (a, b)), k: (m: DFunLikeCoe($e, (a, b)) = (b, a)) → ℕ): k(h) = 0
''');
        expect(errorCodes(c), isEmpty, reason: e);
      }
    });

    test("is read through a projection of its value", () {
      // `(⇑(swap α) (a, b)).1` is `b`.
      expectClean(
        compileOne('''
$equiv
$swap
theorem t(α: Type, a: α, b: α, h: DFunLikeCoe(Swap(α), (a, b)).1 = DFunLikeCoe(Swap(α), (a, b)).1, k: (m: DFunLikeCoe(Swap(α), (a, b)).1 = b) → ℕ): k(h) = 0
'''),
      );
    });

    test('of an opaque equivalence is not', () {
      final c = compileOne('''
$equiv
${swap.substring(0, swap.indexOf(' unfolds to'))}

theorem t(α: Type, a: α, b: α, h: DFunLikeCoe(Swap(α), (a, b)) = DFunLikeCoe(Swap(α), (a, b)), k: (m: DFunLikeCoe(Swap(α), (a, b)) = (b, a)) → ℕ): k(h) = 0
''');
      expect(c.hasErrors, isTrue);
    });

    test('is not another function applied', () {
      final c = compileOne('''
$equiv
$swap
theorem t(α: Type, a: α, b: α, h: DFunLikeCoe(Swap(α), (a, b)) = DFunLikeCoe(Swap(α), (a, b)), k: (m: DFunLikeCoe(Swap(α), (a, b)) = (a, b)) → ℕ): k(h) = 0
''');
      expect(c.hasErrors, isTrue);
    });
  });

  group('an ascription', () {
    // Lean's `PLift`: `WrapDown(WrapUp(n))` is `n` once it reduces.
    const plift = '''
extern Wrap(α: Sort(u)) → Type(u) = PLift

extern WrapUp({α: Sort(u)}, down: α) → Wrap(α) = PLift.up

extern WrapDown({α: Sort(u)}, self: Wrap(α)) → α = PLift.down projects field 1 of WrapUp
''';

    test(
      "types its term at the type it states, for what is solved from it",
      () {
        // `f`'s implicit `m` is solved from `(i: Fin(n))`, not from the type
        // `i` was declared at.
        final c = compileOne('''
$plift
theorem t(n ∈ ℕ, f: {m: ℕ} → (i: Fin(m)) → ℕ, i: Fin(WrapDown(WrapUp(n)))): f((i: Fin(n))) = 0
''');
        expectClean(c);
        final t = declNamed(c, 'M', 't') as IrTheorem;
        IrTerm? implicit;
        visitTerm(t.statement, (x, _) {
          final (head, args) = appSpine(x);
          // The context's variables are bound in the statement.
          if (implicit == null && head is IrBVar && head.name == 'f') {
            implicit = args.first;
          }
        });
        expect(const IrPrinter().term(implicit!), 'n');
      },
    );

    test('still checks its term against that type', () {
      final c = compileOne('''
theorem t(n ∈ ℕ, k ∈ ℕ, f: {m: ℕ} → (i: Fin(m)) → ℕ, i: Fin(k)): f((i: Fin(n))) = 0
''');
      expect(errorCodes(c), contains('PL3001'));
    });
  });
}
