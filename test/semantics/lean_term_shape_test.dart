// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Terms and hashes as Lean's (since 0.94.0): a declaration's parameters
/// hash canonically; `∀ (h: C):` is an explicit binder over a class; a
/// coercion of `Equiv.refl` is the identity; and a λ with more binders than
/// its expected type knows is elaborated after the call meets its expected
/// type, as Lean postpones it.
void main() {
  group('parameters hash canonically', () {
    test('a bounded premise hashes as its unbounded form', () {
      String extern(String premise) =>
          'extern E(α: Type, s: Set(α), p: (x: α) → Prop, h: $premise) → '
          'Prop = E\n';
      final bounded = hashOf(extern('∀ x ∈ s: p(x)'), 'E');
      final unbounded = hashOf(extern('∀ x: α: x ∈ s → p(x)'), 'E');
      expect(bounded, unbounded);
    });

    test('another premise still hashes apart', () {
      String extern(String premise) =>
          'extern E(α: Type, s: Set(α), p: (x: α) → Prop, h: $premise) → '
          'Prop = E\n';
      expect(
        hashOf(extern('∀ x ∈ s: p(x)'), 'E'),
        isNot(hashOf(extern('∀ x: α: p(x)'), 'E')),
      );
    });
  });

  group('∀ (h: C): an explicit binder over a class', () {
    const decls = '''
extern class C(α: Type) → Prop = C
''';

    BinderInfo infoOf(String quantified) {
      final c = compileOne(
        '$decls\ntheorem t(α: Type, P: (x: C(α)) → Prop): $quantified\n',
      );
      expectClean(c);
      final t = declNamed(c, 'M', 't') as IrTheorem;
      return (t.statement as IrQuant).binder.info;
    }

    test('parenthesized, it is explicit', () {
      expect(infoOf('∀ (h: C(α)): P(h)'), BinderInfo.explicit);
    });

    test('bare, it is an instance binder, as before', () {
      expect(infoOf('∀ h: C(α): P(h)'), BinderInfo.instance);
    });

    test('the two hash apart', () {
      expect(
        hashOf(
          '$decls\ntheorem t(α: Type, P: (x: C(α)) → Prop): '
              '∀ (h: C(α)): P(h)\n',
          't',
        ),
        isNot(
          hashOf(
            '$decls\ntheorem t(α: Type, P: (x: C(α)) → Prop): '
                '∀ h: C(α): P(h)\n',
            't',
          ),
        ),
      );
    });

    test('the printer writes it back', () {
      final c = compileOne(
        '$decls\ntheorem t(α: Type, P: (x: C(α)) → Prop): ∀ (h: C(α)): P(h)\n',
      );
      final ast = c.graph['M']!.parsed.module;
      expect(
        const AstPrinter().printModule(ast),
        contains('∀ (h: C(α)): P(h)'),
      );
    });
  });

  group('a coercion of Equiv.refl is the identity', () {
    // Lean's constants, as an import declares them.
    const decls = '''
extern Equiv(α: Sort(u), β: Sort(v)) → Sort(max(max(1, u), v)) = Equiv

extern class DFunLike(F: Sort(u), α: Sort(v), β: (a: α) → Sort(w)) → Sort(max(max(max(1, u), v), w)) = DFunLike

extern class EquivLike(E: Sort(u), α: Sort(v), β: Sort(w)) → Sort(max(max(max(1, u), v), w)) = EquivLike

extern DFunLikeCoe({F: Sort(u)}, {α: Sort(v)}, {β: (a: α) → Sort(w)}, self: DFunLike(F, α, β), e: F, x: α) → β(x) = DFunLike.coe

extern EquivLikeToFunLike({E: Sort(u)}, {α: Sort(v)}, {β: Sort(w)}, self: EquivLike(E, α, β)) → DFunLike(E, α, λ _: α ↦ β) = EquivLike.toFunLike

extern EquivInstEquivLike({α: Sort(u)}, {β: Sort(v)}) → EquivLike(Equiv(α, β), α, β) = Equiv.instEquivLike

extern EquivRefl(α: Sort(u)) → Equiv(α, α) = Equiv.refl

extern EquivSymm({α: Sort(u)}, {β: Sort(v)}, e: Equiv(α, β)) → Equiv(β, α) = Equiv.symm
''';

    String passing(String function) =>
        '''
$decls
theorem t(α: Type, s: Set(α), x: α, h: x ∈ s, g: (m: DFunLikeCoe{EquivLikeToFunLike{EquivInstEquivLike}}($function, x) ∈ s) → ℕ): g(h) = 0
''';

    test('⇑(Equiv.refl α) x meets x', () {
      expectClean(compileOne(passing('EquivRefl(α)')));
    });

    test('⇑(Equiv.refl α).symm x meets x', () {
      expectClean(compileOne(passing('EquivSymm(EquivRefl(α))')));
    });

    test('another equivalence does not', () {
      final c = compileOne(
        '$decls\n'
        'theorem t(α: Type, e: Equiv(α, α), s: Set(α), x: α, h: x ∈ s, '
        'g: (m: DFunLikeCoe{EquivLikeToFunLike{EquivInstEquivLike}}(e, x) '
        '∈ s) → ℕ): g(h) = 0\n',
      );
      expect(c.hasErrors, isTrue);
    });
  });

  test('a λ outrunning its expected type waits for it', () {
    // Lean's `Or.elim`, its result `c` implicit. The second argument's
    // expected type `a → ?c` knows one binder of the λ's two: Lean
    // postpones it, so `c` is the expected `R(x)` (a synonym), not the λ's
    // unfolded `(y: ℕ) → y = y`.
    const decls = '''
extern OrElim({a: Prop}, {b: Prop}, {c: Prop}, h: a ∨ b, left: (ha: a) → c, right: (hb: b) → c) → c = Or.elim

extern R(n ∈ ℕ) → Prop = R unfolds to ∀ y ∈ ℕ: y = y
''';
    final c = compileOne('''
$decls
theorem t(x ∈ ℕ, p: Prop, q: Prop, h: p ∨ q, r: (hq: q) → R(x), e: (y: ℕ) → y = y, g: (m: R(x)) → ℕ): g(OrElim(h, λ hp: p ↦ λ y ∈ ℕ ↦ e(y), r)) = 0
''');
    expect(c.hasErrors, isFalse, reason: '${c.diagnostics}');
    final t = declNamed(c, 'M', 't') as IrTheorem;
    // `OrElim`'s implicit `c`, as the printer writes every argument.
    expect(const IrPrinter().term(t.statement), contains('OrElim(p, q, R(x)'));
  });
}
