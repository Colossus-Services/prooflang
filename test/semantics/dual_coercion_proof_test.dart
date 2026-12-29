// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// The checker's readings of 0.103.0, which `InfHom.dual`'s proofs need
/// (`Mathlib.Order.Hom.Lattice`'s `dual_symm_apply_toFun` lemmas): `max` at
/// the order dual is `min`, a bundled map's coercion is its `toFun`, and
/// two proofs of one proposition are equal.
void main() {
  // `OrderDual`, as an import declares it.
  const orderDual = '''
extern OrderDual(α: Type(u)) → Type(u) = OrderDual unfolds to α
''';

  group('max at the order dual is min', () {
    /// `h: given = c` passed where `expected = c` is, `a`, `b`, `c` at the
    /// order dual of `α`, with the locals [more] after `m: Min(α)`.
    String passed(String given, String expected, {String more = ''}) =>
        '''
$orderDual
theorem t(α: Type, m: Min(α), ${more.isEmpty ? '' : '$more, '}a: OrderDual(α), b: OrderDual(α), c: OrderDual(α), h: $given = c, k: (x: $expected = c) → ℕ): k(h) = 0
''';

    test('both ways', () {
      expectClean(compileOne(passed('max(a, b)', 'min((a: α), (b: α))')));
      expectClean(compileOne(passed('min((a: α), (b: α))', 'max(a, b)')));
    });

    test('and min is max', () {
      expectClean(compileOne(passed('min(a, b)', 'max((a: α), (b: α))')));
    });

    test('nor is max at the order dual max at α', () {
      // Structural unification would unfold `OrderDual(α)` to `α`.
      expect(
        errorCodes(compileOne(passed('max(a, b)', 'max((a: α), (b: α))'))),
        contains('PL3001'),
      );
      expectClean(
        compileOne(
          passed('max((a: OrderDual(OrderDual(α))), b)', 'max((a: α), (b: α))'),
        ),
      );
    });

    test('not at the same type', () {
      expect(
        errorCodes(compileOne(passed('max(a, b)', 'min(a, b)'))),
        contains('PL3001'),
      );
    });

    test('not while a local instance at the order dual may provide it', () {
      // Lean's search may take `x`, not `OrderDual.instMax`.
      expect(
        errorCodes(
          compileOne(
            passed(
              'max(a, b)',
              'min((a: α), (b: α))',
              more: 'x: Max(OrderDual(α))',
            ),
          ),
        ),
        contains('PL3001'),
      );
    });
  });

  group("a bundled map's coercion is its toFun", () {
    const supHom = '''
extern SupHom(α: Type(u), β: Type(v), a: Max(α), a': Max(β)) → Type(max(u, v)) = SupHom

extern SupHomToFun({α: Type(u)}, {β: Type(v)}, a: Max(α), a': Max(β), self: SupHom(α, β), x: α) → β = SupHom.toFun

extern class DFunLike(F: Sort(u), α: outParam(Sort(v)), β: outParam((x: α) → Sort(w))) → Sort(max(max(max(1, u), v), w)) = DFunLike

extern DFunLikeCoe({F: Sort(u)}, {α: outParam(Sort(v))}, {β: outParam((x: α) → Sort(w))}, self: DFunLike(F, α, β), a: F, x: α) → β(x) = DFunLike.coe
''';

    /// `h: given = c` passed where `expected = c` is.
    String passed(String given, String expected) =>
        '''
$supHom
theorem t(α: Type, β: Type, ma: Max(α), mb: Max(β), f: SupHom(α, β), g: SupHom(α, β), a: α, c: β, h: $given = c, k: (x: $expected = c) → ℕ): k(h) = 0
''';

    test('both ways', () {
      expectClean(
        compileOne(passed('SupHomToFun(f, a)', '(DFunLikeCoe(f, a): β)')),
      );
      expectClean(
        compileOne(passed('(DFunLikeCoe(f, a): β)', 'SupHomToFun(f, a)')),
      );
    });

    test('not of another map', () {
      expect(
        errorCodes(
          compileOne(passed('SupHomToFun(g, a)', '(DFunLikeCoe(f, a): β)')),
        ),
        contains('PL3001'),
      );
    });

    test('a coercion ascribed at another type than its parameter is '
        "stated at the parameter's in Lean", () {
      // `InfHom.mk`'s `toFun : α → β` given `⇑f` of `f: SupHom(αᵒᵈ, βᵒᵈ)`:
      // Lean, given no implicit, would solve `α` from the coercion's own
      // ascription, `OrderDual α`.
      final c = compileOne('''
$orderDual
$supHom
extern Use({α: Type(u)}, {β: Type(v)}, g: α → β) → Prop = Foo.use

theorem t(α: Type, β: Type, ma: Max(α), mb: Max(β), f: SupHom(OrderDual(α), OrderDual(β))): Use(((DFunLikeCoe(f): (x: OrderDual(α)) → OrderDual(β)): α → β))
''');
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
          'Foo.use (show α → β from '
          '((DFunLike.coe f : OrderDual α → OrderDual β)))',
        ),
      );
    });

    test('so is a local of a synonym type, read by its own type', () {
      final c = compileOne('''
$orderDual
extern Use({α: Type(u)}, {β: Type(v)}, g: α → β) → Prop = Foo.use

theorem t(α: Type, β: Type, g: (x: OrderDual(α)) → OrderDual(β)): Use((g: α → β))
''');
      expectClean(c);
      final env = c.environment;
      final lean = LeanCodegen(
        typeOf: (r) => env[r]?.type,
        structureOf: env.structure,
        externOf: env.extern,
        planner: ProofPlanner(),
      ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
      expect(lean, contains('Foo.use (show α → β from g)'));
    });

    test("not another structure's toFun", () {
      final c = compileOne('''
$supHom
extern InfHom(α: Type(u), β: Type(v), a: Min(α), a': Min(β)) → Type(max(u, v)) = InfHom

extern InfHomToFun({α: Type(u)}, {β: Type(v)}, a: Min(α), a': Min(β), self: InfHom(α, β), x: α) → β = InfHom.toFun

theorem t(α: Type, β: Type, ma: Max(α), mb: Max(β), na: Min(α), nb: Min(β), f: SupHom(α, β), i: InfHom(α, β), a: α, c: β, h: InfHomToFun(i, a) = c, k: (x: (DFunLikeCoe(f, a): β) = c) → ℕ): k(h) = 0
''');
      expect(errorCodes(c), contains('PL3001'));
    });
  });

  group('two proofs of one proposition are equal', () {
    const proofs = '''
extern Refl1(n: ℕ) → (n = n) = Foo.refl1

extern Refl2(n: ℕ) → (n = n) = Foo.refl2

extern AddZero(n: ℕ) → (n + 0 = n) = Foo.addZero

extern One → ℕ = Foo.one

extern Uno → ℕ = Foo.uno
''';

    test('of one statement', () {
      final c = compileOne('''
$proofs
theorem t(n: ℕ, Q: (p: n = n) → Prop, h: Q(Refl1(n)), k: (x: Q(Refl2(n))) → ℕ): k(h) = 0
''');
      expectClean(c);
    });

    test('of a constant declared a proposition (0.152.0)', () {
      // `IsTopologicalAddGroup W`, by a lemma and by an auxiliary proof.
      String of(String type) =>
          '''
extern Lawful(n: ℕ) → $type = Foo.Lawful

extern Lawful1(n: ℕ) → Lawful(n) = Foo.lawful1

extern Lawful2(n: ℕ) → Lawful(n) = Foo.lawful2

theorem t(n: ℕ, Q: (p: Lawful(n)) → Prop, h: Q(Lawful1(n)), k: (x: Q(Lawful2(n))) → ℕ): k(h) = 0
''';
      expectClean(compileOne(of('Prop')));
      expect(errorCodes(compileOne(of('Type'))), contains('PL3001'));
    });

    test('not of two statements', () {
      final c = compileOne('''
$proofs
theorem t(n: ℕ, Q: {P: Prop} → (p: P) → Prop, h: Q(Refl1(n)), k: (x: Q(AddZero(n))) → ℕ): k(h) = 0
''');
      expect(errorCodes(c), contains('PL3001'));
    });

    test('not two values that are no proofs', () {
      final c = compileOne('''
$proofs
theorem t(Q: (m: ℕ) → Prop, h: Q(One), k: (x: Q(Uno)) → ℕ): k(h) = 0
''');
      expect(errorCodes(c), contains('PL3001'));
    });
  });
}
