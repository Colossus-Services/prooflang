// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/semantics/compilation.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Two functors that take every object and every arrow to the same are one
/// (since 0.159.0), where one of them is an identity or a composition, which the
/// import keeps folded: `Iso.refl` is then an isomorphism between the two. Lean
/// itself checks these forms on `Mathlib.CategoryTheory.Products.Basic` and
/// `Monoidal.Opposite` (`import_roundtrip_*_test.dart`).
void main() {
  const categories = '''
extern class Quiver.{v, u}(V: Type(u)) → Sort(max(u + 1, v + 2)) = Quiver from Mathlib.Combinatorics.Quiver.Basic

extern Hom({V: Type(u)}, self: Quiver.{v, u}(V), a: V, a': V) → Type(v) = Quiver.Hom from Mathlib.Combinatorics.Quiver.Basic

extern class Category.{v, u}(obj: Type(u)) → Type(max(u, v + 1)) = CategoryTheory.Category from Mathlib.CategoryTheory.Category.Basic

extern Functor(C: Type(u), a: Category.{v, u}(C), D: Type(u), a': Category.{v, u}(D)) → Type(max(u, v)) = CategoryTheory.Functor from Mathlib.CategoryTheory.Functor.Basic

extern Make({C: Type(u)}, a: Category.{v, u}(C), {D: Type(u)}, a': Category.{v, u}(D), obj: C → D, map: {X: C} → {Y: C} → Hom(X, Y) → Hom(obj(X), obj(Y)), p: ℕ, q: ℕ) → Functor(C, D) = CategoryTheory.Functor.mk from Mathlib.CategoryTheory.Functor.Basic

extern Obj({C: Type(u)}, a: Category.{v, u}(C), {D: Type(u)}, a': Category.{v, u}(D), self: Functor(C, D), X: C) → D = CategoryTheory.Functor.obj from Mathlib.CategoryTheory.Functor.Basic projects field 1 of Make

extern Map({C: Type(u)}, a: Category.{v, u}(C), {D: Type(u)}, a': Category.{v, u}(D), self: Functor(C, D), {X: C}, {Y: C}, f: Hom(X, Y)) → Hom(Obj(self, X), Obj(self, Y)) = CategoryTheory.Functor.map from Mathlib.CategoryTheory.Functor.Basic projects field 2 of Make

extern Ident(C: Type(u), a: Category.{v, u}(C)) → Functor(C, C) = CategoryTheory.Functor.id from Mathlib.CategoryTheory.Functor.Basic

extern Then({C: Type(u)}, a: Category.{v, u}(C), {D: Type(u)}, a': Category.{v, u}(D), {E: Type(u)}, a'': Category.{v, u}(E), F: Functor(C, D), G: Functor(D, E)) → Functor(C, E) = CategoryTheory.Functor.comp from Mathlib.CategoryTheory.Functor.Basic

extern Pairs(C: Type(u), a: Category.{v, u}(C), D: Type(u), a': Category.{v, u}(D)) → Category.{v, u}(C × D) = CategoryTheory.prod' from Mathlib.CategoryTheory.Products.Basic

extern Swap(C: Type(u), a: Category.{v, u}(C), D: Type(u), a': Category.{v, u}(D)) → Functor(C × D, D × C) = CategoryTheory.Prod.swap from Mathlib.CategoryTheory.Products.Basic unfolds to Make((λ X: C × D ↦ (X.2, X.1)), (λ {X: C × D} ↦ λ {Y: C × D} ↦ λ f: Hom(X, Y) ↦ (f.2, f.1)), 0, 0)

''';

  /// `p : P(F)` where `k` takes a `P(G)`: clean only where the two are one.
  void expectMeets(String functor, String other, {bool meets = true}) {
    final c = compileOne(
      '${categories}theorem t(C: Type(u), a: Category.{v, u}(C), D: Type(u), '
      'b: Category.{v, u}(D), E: Functor(C, C), '
      'P: Functor(C × D, C × D) → Type, Q: Functor(C, C) → Type, '
      'p: $functor, k: (q: $other) → ℕ): k(p) = 0\n',
    );
    if (meets) {
      expectClean(c);
    } else {
      expect(errorCodes(c), contains('PL3001'), reason: '$functor, $other');
    }
  }

  const round = 'Then(Swap(C, D), Swap(D, C))';

  test('swapping a pair twice is the identity', () {
    expectMeets('P($round)', 'P(Ident(C × D))');
  });

  test('a pair is one of its components, where a case asks for them', () {
    // `match p with | (x, y) => x` at any pair `p`, as Lean names a `match`.
    const match = '''
extern Match({A: Type}, {B: Type}, motive: A × B → Type, p: A × B, h: (x: A) → (y: B) → motive((x, y))) → motive(p) = Foo.f.match_1 from Foo.Bar

''';
    Compilation taking(String component) => compileOne(
      '${match}theorem t(A: Type, q: A × A, P: A → Type, '
      'p: P(Match((λ r: A × A ↦ A), q, (λ x: A ↦ λ y: A ↦ x))), '
      'k: (s: P($component)) → ℕ): k(p) = 0\n',
    );
    expectClean(taking('q.1'));
    expect(errorCodes(taking('q.2')), contains('PL3001'));
  });

  test('another functor is not the identity', () {
    expectMeets('Q(E)', 'Q(Ident(C))', meets: false);
    expectMeets('Q(Then(E, E))', 'Q(E)', meets: false);
    expectMeets('P(Then($round, $round))', 'P($round)');
  });
}
