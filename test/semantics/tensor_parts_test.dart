// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// What is read off an object made by a monoidal structure (since 0.157.0):
/// `(M ⊗ N).X`, `(F ⊗ G).obj X`, `(Y ⊗ Z).left`, a category's action on itself;
/// the arrows of graded objects; and one representation restricted along a
/// composition of maps, or one after the other. Lean itself checks these forms
/// on the modules of `Mathlib.CategoryTheory.Monoidal` and of
/// `Mathlib.RepresentationTheory` (`import_roundtrip_*_test.dart`).
void main() {
  const categories = '''
extern class Quiver.{v, u}(V: Type(u)) → Sort(max(u + 1, v + 2)) = Quiver from Mathlib.Combinatorics.Quiver.Basic

extern Hom({V: Type(u)}, self: Quiver.{v, u}(V), a: V, a': V) → Type(v) = Quiver.Hom from Mathlib.Combinatorics.Quiver.Basic

extern class Category.{v, u}(obj: Type(u)) → Type(max(u, v + 1)) = CategoryTheory.Category from Mathlib.CategoryTheory.Category.Basic

extern class MonoidalStruct(C: Type(u), a: Category.{v, u}(C)) → Type(max(u, v)) = CategoryTheory.MonoidalCategoryStruct from Mathlib.CategoryTheory.Monoidal.Category

extern class Monoidal(C: Type(u), a: Category.{v, u}(C)) → Type(max(u, v)) = CategoryTheory.MonoidalCategory from Mathlib.CategoryTheory.Monoidal.Category

extern ToStruct({C: Type(u)}, {a: Category.{v, u}(C)}, self: Monoidal(C)) → MonoidalStruct(C) = CategoryTheory.MonoidalCategory.toMonoidalCategoryStruct from Mathlib.CategoryTheory.Monoidal.Category

extern Tensor({C: Type(u)}, {a: Category.{v, u}(C)}, self: MonoidalStruct(C), X: C, Y: C) → C = CategoryTheory.MonoidalCategoryStruct.tensorObj from Mathlib.CategoryTheory.Monoidal.Category

extern Unit(C: Type(u), {a: Category.{v, u}(C)}, self: MonoidalStruct(C)) → C = CategoryTheory.MonoidalCategoryStruct.tensorUnit from Mathlib.CategoryTheory.Monoidal.Category

extern Functor(C: Type(u₁), a: Category.{v₁, u₁}(C), D: Type(u₂), a': Category.{v₂, u₂}(D)) → Type(max(v₁, max(v₂, max(u₁, u₂)))) = CategoryTheory.Functor from Mathlib.CategoryTheory.Functor.Basic

extern Obj({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), self: Functor(C, D), a'': C) → D = CategoryTheory.Functor.obj from Mathlib.CategoryTheory.Functor.Basic

extern Mon(C: Type(u), a: Category.{v, u}(C), a': Monoidal(C)) → Type(max(u, v)) = CategoryTheory.Mon from Mathlib.CategoryTheory.Monoidal.Mon

extern MonX({C: Type(u)}, a: Category.{v, u}(C), a': Monoidal(C), self: Mon(C)) → C = CategoryTheory.Mon.X from Mathlib.CategoryTheory.Monoidal.Mon

extern Over({T: Type(u)}, a: Category.{v, u}(T), X: T) → Type(max(u, v)) = CategoryTheory.Over from Mathlib.CategoryTheory.Comma.Over.Basic

extern Left({T: Type(u)}, a: Category.{v, u}(T), {X: T}, U: Over(X)) → T = CategoryTheory.Over.left from Mathlib.CategoryTheory.Comma.Over.Basic

extern OverHom({T: Type(u)}, a: Category.{v, u}(T), {X: T}, U: Over(X)) → Hom(Left(U), X) = CategoryTheory.Over.hom from Mathlib.CategoryTheory.Comma.Over.Basic

extern class HasPullback({C: Type(u)}, a: Category.{v, u}(C), {X: C}, {Y: C}, {Z: C}, f: Hom(X, Z), g: Hom(Y, Z)) → Prop = CategoryTheory.Limits.HasPullback from Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

extern Pullback({C: Type(u)}, a: Category.{v, u}(C), {X: C}, {Y: C}, {Z: C}, f: Hom(X, Z), g: Hom(Y, Z), h: HasPullback(f, g)) → C = CategoryTheory.Limits.pullback from Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

extern OverMonoidal({C: Type(u)}, a: Category.{v, u}(C), X: C) → Monoidal(Over(X)) = CategoryTheory.Over.cartesianMonoidalCategory from Mathlib.CategoryTheory.Monoidal.Cartesian.Over

''';

  /// `p : P(given)` where `k` takes one of `P(other)`, both of [type]: clean
  /// only where the two are one.
  Compilation meet(
    String declarations,
    String params,
    String type,
    String given,
    String other,
  ) => compileOne(
    '${declarations}theorem t($params, P: (W: $type) → Type, p: P($given), '
    'k: (q: P($other)) → ℕ): k(p) = 0\n',
  );

  /// Expects [c] refused for two types that are not one.
  void expectApart(Compilation c) => expect(errorCodes(c), contains('PL3001'));

  group('of X ⊗ Y', () {
    const c = 'C: Type(u), a: Category.{v, u}(C), m: Monoidal(C)';

    test('the object of a monoid object is the product of theirs', () {
      const params = '$c, M: Mon(C), N: Mon(C)';
      const whole = 'MonX(Tensor(M, N))';
      expectClean(
        meet(categories, params, 'C', whole, 'Tensor(MonX(M), MonX(N))'),
      );
      expectApart(
        meet(categories, params, 'C', whole, 'Tensor(MonX(N), MonX(M))'),
      );
      // A local structure of the monoid objects may be another.
      expectApart(
        meet(
          categories,
          '$c, b: Monoidal(Mon(C)), M: Mon(C), N: Mon(C)',
          'C',
          whole,
          'Tensor(MonX(M), MonX(N))',
        ),
      );
    });

    test('what a group acts on is the product of theirs (0.160.0)', () {
      const actions =
          '''
${categories}extern Act(V: Type(u), a: Category.{v, u}(V), G: Type(w), a': Monoid(G)) → Type(max(u, max(v, w))) = Action from Mathlib.CategoryTheory.Action.Basic

extern ActV({V: Type(u)}, a: Category.{v, u}(V), {G: Type(w)}, a': Monoid(G), self: Act(V, G)) → V = Action.V from Mathlib.CategoryTheory.Action.Basic

''';
      const params = '$c, G: Type(w), g: Monoid(G), M: Act(C, G), N: Act(C, G)';
      const whole = 'ActV(Tensor(M, N))';
      expectClean(
        meet(actions, params, 'C', whole, 'Tensor(ActV(M), ActV(N))'),
      );
      expectApart(
        meet(actions, params, 'C', whole, 'Tensor(ActV(N), ActV(M))'),
      );
      expectApart(
        meet(
          actions,
          '$params, b: Monoidal(Act(C, G))',
          'C',
          whole,
          'Tensor(ActV(M), ActV(N))',
        ),
      );
    });

    test('the values of functors are the products of theirs', () {
      const params =
          '$c, J: Type(w), b: Category.{z, w}(J), F: Functor(J, C), '
          'G: Functor(J, C), j: J, i: J';
      const whole = 'Obj(Tensor(F, G), j)';
      expectClean(
        meet(categories, params, 'C', whole, 'Tensor(Obj(F, j), Obj(G, j))'),
      );
      expectApart(
        meet(categories, params, 'C', whole, 'Tensor(Obj(F, i), Obj(G, j))'),
      );
      expectApart(
        meet(
          categories,
          '$params, s: Monoidal(Functor(J, C))',
          'C',
          whole,
          'Tensor(Obj(F, j), Obj(G, j))',
        ),
      );
    });

    test('over an object is the pullback, where that is stated', () {
      const params =
          'C: Type(u), a: Category.{v, u}(C), X: C, Y: Over(X), Z: Over(X)';
      const pullback = 'Pullback(OverHom(Y), OverHom(Z))';
      expectClean(
        meet(
          categories,
          params,
          'C',
          'Left(Tensor{self := ToStruct{self := OverMonoidal(X)}}(Y, Z))',
          pullback,
        ),
      );
      // No structure of `Over X` is a global instance.
      expectApart(
        meet(categories, params, 'C', 'Left(Tensor(Y, Z))', pullback),
      );
    });
  });

  test('X ⊗ Y of types is their product', () {
    String given(String other) =>
        '${categories}theorem t(X: Type, Y: Type, '
        'p: Tensor{C := Type}(X, Y), k: (q: $other) → ℕ): k(p) = 0\n';
    expectClean(compileOne(given('X × Y')));
    expectApart(compileOne(given('Y × X')));
  });

  group('a monoidal category acting on itself', () {
    const actions =
        '''
${categories}extern class ActionStruct(C: Type(u₁), D: Type(u₂), a: Category.{v₁, u₁}(C), a': Category.{v₂, u₂}(D), a'': MonoidalStruct(C)) → Type(max(max(u₁, u₂), max(v₁, v₂))) = CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct from Mathlib.CategoryTheory.Monoidal.Action.Basic

extern Act({C: Type(u₁)}, {D: Type(u₂)}, {a: Category.{v₁, u₁}(C)}, {a': Category.{v₂, u₂}(D)}, {a'': MonoidalStruct(C)}, self: ActionStruct(C, D), c: C, d: D) → D = CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionObj from Mathlib.CategoryTheory.Monoidal.Action.Basic

''';
    const params =
        'C: Type(u), a: Category.{v, u}(C), m: Monoidal(C), X: C, Y: C';

    test('acts by its tensor product', () {
      expectClean(meet(actions, params, 'C', 'Act(X, Y)', 'Tensor(X, Y)'));
      expectApart(meet(actions, params, 'C', 'Act(X, Y)', 'Tensor(Y, X)'));
    });

    test('may not, under a local action', () {
      expectApart(
        meet(
          actions,
          '$params, s: ActionStruct(C, C)',
          'C',
          'Act(X, Y)',
          'Tensor(X, Y)',
        ),
      );
    });
  });

  test('an arrow of graded objects is a family of arrows', () {
    String applied(String params, String at) =>
        '''
${categories}extern Graded(β: Type(w), C: Type(u)) → Type(max(w, u)) = CategoryTheory.GradedObject from Mathlib.CategoryTheory.GradedObject unfolds to β → C

theorem t(C: Type(u), a: Category.{v, u}(C), β: Type(w), $params, i: β, j: β, k: (g: Hom(X(i), Y(i))) → ℕ): k(f($at)) = 0
''';
    const arrow = 'X: Graded(β, C), Y: Graded(β, C), f: Hom(X, Y)';
    expectClean(compileOne(applied(arrow, 'i')));
    expectApart(compileOne(applied(arrow, 'j')));
    // Under a local category an arrow may be anything.
    expect(
      errorCodes(
        compileOne(
          applied('b: Category.{z, max(w, u)}(Graded(β, C)), $arrow', 'i'),
        ),
      ),
      isNotEmpty,
    );
  });

  group('a representation restricted', () {
    const representations = '''
extern class Semiring(α: Type(u)) → Type(u) = Semiring from Mathlib.Algebra.Ring.Defs

extern class MulOne(M: Type(u)) → Type(u) = MulOne from Mathlib.Algebra.Group.Defs

extern MonoidToMulOne({M: Type(u)}, self: Monoid(M)) → MulOne(M) = Foo.toMulOne from Foo.Bar

extern MonoidHom(M: Type(u), N: Type(v), a: MulOne(M), a': MulOne(N)) → Type(max(u, v)) = MonoidHom from Mathlib.Algebra.Group.Hom.Defs

extern MonoidHomComp({M: Type(u)}, {N: Type(v)}, {P: Type(w)}, a: MulOne(M), a': MulOne(N), a'': MulOne(P), hnp: MonoidHom(N, P), hmn: MonoidHom(M, N)) → MonoidHom(M, P) = MonoidHom.comp from Mathlib.Algebra.Group.Hom.Defs

extern MonoidHomId(M: Type(u), a: MulOne(M)) → MonoidHom(M, M) = MonoidHom.id from Mathlib.Algebra.Group.Hom.Defs

extern Rep(k: Type(u), G: Type(v), a: Semiring(k), a': Monoid(G)) → Type(max(u, v)) = Rep from Mathlib.RepresentationTheory.Rep.Basic

extern Res({k: Type(u)}, a: Semiring(k), {G: Type(v)}, {H: Type(w)}, a': Monoid(G), a'': Monoid(H), f: MonoidHom(H, G), M: Rep(k, G)) → Rep(k, H) = Rep.res from Mathlib.RepresentationTheory.Rep.Res

''';
    const params =
        'R: Type(u), r: Semiring(R), G: Type(v), H: Type(v), K: Type(v), '
        'b: Monoid(G), c: Monoid(H), d: Monoid(K), f: MonoidHom(G, H), '
        'g: MonoidHom(H, K), g2: MonoidHom(H, K), A: Rep(R, G), C: Rep(R, K)';

    test('along a composition is so along one map, then the other', () {
      const composed = 'Res(MonoidHomComp(g, f), C)';
      expectClean(
        meet(
          representations,
          params,
          'Rep(R, G)',
          composed,
          'Res(f, Res(g, C))',
        ),
      );
      expectApart(
        meet(
          representations,
          params,
          'Rep(R, G)',
          composed,
          'Res(f, Res(g2, C))',
        ),
      );
    });

    test('along the identity is itself', () {
      expectClean(
        meet(
          representations,
          params,
          'Rep(R, G)',
          'Res(MonoidHomId(G), A)',
          'A',
        ),
      );
      expectApart(
        meet(
          representations,
          '$params, e: MonoidHom(G, G)',
          'Rep(R, G)',
          'Res(e, A)',
          'A',
        ),
      );
    });
  });
}
