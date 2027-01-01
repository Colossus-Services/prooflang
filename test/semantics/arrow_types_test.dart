// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// Arrows that are a type of what their ends are made of (since 0.158.0): in a
/// sum or a join of categories, between quivers, in a free category and in the
/// fundamental groupoid, and where a category's structure of arrows is given
/// before its laws. Lean itself checks these forms on
/// `Mathlib.CategoryTheory.Sums.Basic`, `Join.Basic`, `Category.ReflQuiv` and the
/// like (`import_roundtrip_*_test.dart`).
void main() {
  const categories = '''
extern class Quiver.{v, u}(V: Type(u)) → Sort(max(u + 1, v + 2)) = Quiver from Mathlib.Combinatorics.Quiver.Basic

extern Hom({V: Type(u)}, self: Quiver.{v, u}(V), a: V, a': V) → Type(v) = Quiver.Hom from Mathlib.Combinatorics.Quiver.Basic

extern class Category.{v, u}(obj: Type(u)) → Type(max(u, v + 1)) = CategoryTheory.Category from Mathlib.CategoryTheory.Category.Basic

extern Functor(C: Type(u₁), a: Category.{v₁, u₁}(C), D: Type(u₂), a': Category.{v₂, u₂}(D)) → Type(max(v₁, max(v₂, max(u₁, u₂)))) = CategoryTheory.Functor from Mathlib.CategoryTheory.Functor.Basic

extern Obj({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), self: Functor(C, D), a'': C) → D = CategoryTheory.Functor.obj from Mathlib.CategoryTheory.Functor.Basic

''';

  /// `f : given` where `k` takes one of [other]: clean only where the two are
  /// one type.
  void expectMeets(
    String declarations,
    String params,
    String given,
    String other, {
    bool meets = true,
  }) {
    final c = compileOne(
      '${declarations}theorem t($params, f: $given, k: (g: $other) → ℕ): '
      'k(f) = 0\n',
    );
    if (meets) {
      expectClean(c);
    } else {
      expect(errorCodes(c), contains('PL3001'), reason: '$given, $other');
    }
  }

  group('in a sum of two categories', () {
    const sums =
        '''
${categories}extern Lifted.{r, s}(α: Type(s)) → Type(max(s, r)) = ULift from Init.Prelude

extern Sums(α: Type(u), β: Type(v)) → Type(max(u, v)) = Sum from Init.Core

extern Inl({α: Type(u)}, {β: Type(v)}, a: α) → Sums(α, β) = Sum.inl from Init.Core

extern Inr({α: Type(u)}, {β: Type(v)}, a: β) → Sums(α, β) = Sum.inr from Init.Core

extern OfSides({A: Type(u)}, a: Category.{v, u}(A), {B: Type(u)}, a': Category.{v, u}(B), {C: Type(u)}, a'': Category.{v, u}(C), F: Functor(A, C), G: Functor(B, C)) → Functor(Sums(A, B), C) = CategoryTheory.Functor.sum' from Mathlib.CategoryTheory.Sums.Basic

''';
    const params =
        'C: Type(u), a: Category.{v, u}(C), D: Type(u), b: Category.{v, u}(D), '
        'X: C, Y: C, Z: D';
    const inl = '(Inl(X): Sums(C, D))';

    test('an arrow of one side is that arrow, lifted', () {
      const lifted = 'Lifted.{v, v}(Hom(X, Y))';
      expectMeets(sums, params, 'Hom($inl, Inl(Y))', lifted);
      expectMeets(sums, params, 'Hom($inl, Inl(X))', lifted, meets: false);
    });

    test('there is none from one side to the other', () {
      expectMeets(
        sums,
        '$params, E: Type(v)',
        'Hom($inl, Inr(Z))',
        'Lifted.{v, v}(E)',
        meets: false,
      );
    });

    test('may be another under a local category', () {
      expectMeets(
        sums,
        '$params, c: Category.{v, u}(Sums(C, D))',
        'Hom($inl, Inl(Y))',
        'Lifted.{v, v}(Hom(X, Y))',
        meets: false,
      );
    });

    test('a functor given by its sides is the one of each', () {
      const more =
          '$params, E: Type(u), c: Category.{v, u}(E), F: Functor(C, E), '
          'G: Functor(D, E), P: E → Type';
      const functor = 'OfSides(F, G)';
      expectMeets(sums, more, 'P(Obj($functor, Inl(X)))', 'P(Obj(F, X))');
      expectMeets(sums, more, 'P(Obj($functor, Inr(Z)))', 'P(Obj(G, Z))');
      expectMeets(
        sums,
        more,
        'P(Obj($functor, Inl(X)))',
        'P(Obj(F, Y))',
        meets: false,
      );
    });
  });

  test('in the free category on a quiver an arrow is a path', () {
    const paths =
        '''
${categories}extern Paths(V: Type(u)) → Type(u) = CategoryTheory.Paths from Mathlib.CategoryTheory.PathCategory.Basic unfolds to V

extern Path({V: Type(u)}, a: Quiver.{v, u}(V), x: V, y: V) → Type(max(u, v)) = Quiver.Path from Mathlib.Combinatorics.Quiver.Path

''';
    const params =
        'V: Type(u), q: Quiver.{v, u}(V), x: Paths(V), y: Paths(V), a: V, b: V';
    expectMeets(paths, params, 'Hom(x, y)', 'Path{V := Paths(V)}(x, y)');
    expectMeets(paths, params, 'Hom(x, y)', 'Path(a, b)', meets: false);
  });

  test('in the fundamental groupoid an arrow is a class of paths', () {
    const spaces =
        '''
${categories}extern class Space(X: Type(u)) → Type(u) = TopologicalSpace from Mathlib.Topology.Defs.Basic

extern Groupoid(X: Type(u)) → Type(u) = FundamentalGroupoid from Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

extern Point({X: Type(u)}, self: Groupoid(X)) → X = FundamentalGroupoid.as from Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

extern Classes({X: Type(u)}, a: Space(X), x: X, y: X) → Type(u) = Path.Homotopic.Quotient from Mathlib.Topology.Homotopy.Path

''';
    const params = 'X: Type(u), s: Space(X), x: Groupoid(X), y: Groupoid(X)';
    expectMeets(spaces, params, 'Hom(x, y)', 'Classes(Point(x), Point(y))');
    expectMeets(
      spaces,
      params,
      'Hom(x, y)',
      'Classes(Point(y), Point(x))',
      meets: false,
    );
  });

  test('where the arrows are given before the laws of the category', () {
    const algebras =
        '''
${categories}extern class Struct.{v, u}(obj: Type(u)) → Type(max(u, v + 1)) = CategoryTheory.CategoryStruct from Mathlib.CategoryTheory.Category.Basic

extern ToQuiver({obj: Type(u)}, self: Struct.{v, u}(obj)) → Quiver.{v, u}(obj) = CategoryTheory.CategoryStruct.toQuiver from Mathlib.CategoryTheory.Category.Basic

extern Algebra(n: ℕ) → Type = CategoryTheory.Endofunctor.Algebra from Mathlib.CategoryTheory.Endofunctor.Algebra

extern AlgebraHom({n: ℕ}, A: Algebra(n), B: Algebra(n)) → Type = CategoryTheory.Endofunctor.Algebra.Hom from Mathlib.CategoryTheory.Endofunctor.Algebra

extern Arrows(n: ℕ) → Struct.{0, 0}(Algebra(n)) = CategoryTheory.Endofunctor.Algebra.instCategoryStruct from Mathlib.CategoryTheory.Endofunctor.Algebra

''';
    const params = 'n: ℕ, A: Algebra(n), B: Algebra(n)';
    const arrow = 'Hom{self := ToQuiver{self := Arrows(n)}}(A, B)';
    expectMeets(algebras, params, arrow, 'AlgebraHom(A, B)');
    expectMeets(algebras, params, arrow, 'AlgebraHom(B, A)', meets: false);
  });
}
