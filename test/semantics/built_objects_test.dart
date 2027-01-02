// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// Objects Mathlib builds by a definition, read as what they are made of (since
/// 0.159.0): the product in a center, the category a simplex stands for, and a
/// structure taken apart and built again. Each is `rfl` in Mathlib. Lean itself
/// checks these forms on `CategoryTheory.Monoidal.Center`,
/// `SimplicialSet.Nerve` and `CategoryTheory.Limits.Cones`
/// (`import_roundtrip_*_test.dart`).
void main() {
  /// `p : given` where `k` takes one of [other]: clean only where the two are
  /// one type.
  void expectMeets(
    String declarations,
    String params,
    String given,
    String other, {
    bool meets = true,
  }) {
    final c = compileOne(
      '${declarations}theorem t($params, p: $given, k: (q: $other) → ℕ): '
      'k(p) = 0\n',
    );
    if (meets) {
      expectClean(c);
    } else {
      expect(errorCodes(c), contains('PL3001'), reason: '$given, $other');
    }
  }

  const categories = '''
extern class Category.{v, u}(obj: Type(u)) → Type(max(u, v + 1)) = CategoryTheory.Category from Mathlib.CategoryTheory.Category.Basic

''';

  group('in a center', () {
    const center =
        '''
${categories}extern class Monoidal.{v, u}(C: Type(u), a: Category.{v, u}(C)) → Type(max(u, v + 1)) = CategoryTheory.MonoidalCategory from Mathlib.CategoryTheory.Monoidal.Category

extern class Struct.{v, u}(C: Type(u), a: Category.{v, u}(C)) → Type(max(u, v + 1)) = CategoryTheory.MonoidalCategoryStruct from Mathlib.CategoryTheory.Monoidal.Category

extern Product({C: Type(u)}, a: Category.{v, u}(C), self: Struct.{v, u}(C), X: C, Y: C) → C = CategoryTheory.MonoidalCategoryStruct.tensorObj from Mathlib.CategoryTheory.Monoidal.Category

extern Center(C: Type(u), a: Category.{v, u}(C), b: Monoidal.{v, u}(C)) → Type(max(u, v)) = CategoryTheory.Center from Mathlib.CategoryTheory.Monoidal.Center

extern Joined({C: Type(u)}, a: Category.{v, u}(C), b: Monoidal.{v, u}(C), X: Center(C), Y: Center(C)) → Center(C) = CategoryTheory.Center.tensorObj from Mathlib.CategoryTheory.Monoidal.Center

''';
    const params =
        'C: Type(u), a: Category.{v, u}(C), b: Monoidal.{v, u}(C), '
        'X: Center(C), Y: Center(C), P: Center(C) → Type';

    test('a product is the one Mathlib names', () {
      expectMeets(center, params, 'P(Product(X, Y))', 'P(Joined(X, Y))');
      expectMeets(
        center,
        params,
        'P(Product(X, Y))',
        'P(Joined(Y, X))',
        meets: false,
      );
    });

    test('may be another at a local structure', () {
      expectMeets(
        center,
        '$params, c: Category.{v, max(u, v)}(Center(C)), '
            's: Struct.{v, max(u, v)}(Center(C))',
        'P(Product{c, s}(X, Y))',
        'P(Joined(X, Y))',
        meets: false,
      );
    });
  });

  test('the category a simplex stands for is that of `Fin (n + 1)`', () {
    const simplices =
        '''
${categories}extern Bundled(c: Type(u) → Type(v)) → Type(max(u + 1, v)) = CategoryTheory.Bundled from Mathlib.CategoryTheory.ConcreteCategory.Bundled

extern Carrier({c: Type(u) → Type(v)}, self: Bundled(c)) → Type(u) = CategoryTheory.Bundled.α from Mathlib.CategoryTheory.ConcreteCategory.Bundled

extern Categories → Type(1) = CategoryTheory.Cat from Mathlib.CategoryTheory.Category.Cat unfolds to Bundled(Category.{0, 0})

extern Functor.{v₁, v₂, u₁, u₂}(C: Type(u₁), a: Category.{v₁, u₁}(C), D: Type(u₂), a': Category.{v₂, u₂}(D)) → Type(max(v₁, max(v₂, max(u₁, u₂)))) = CategoryTheory.Functor from Mathlib.CategoryTheory.Functor.Basic

extern Obj({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), self: Functor.{v₁, v₂, u₁, u₂}(C, D), X: C) → D = CategoryTheory.Functor.obj from Mathlib.CategoryTheory.Functor.Basic

extern Simplex → Type = SimplexCategory from Mathlib.AlgebraicTopology.SimplexCategory.Defs

extern Length(self: Simplex) → ℕ = SimplexCategory.len from Mathlib.AlgebraicTopology.SimplexCategory.Defs

extern AsCategory → Functor.{0, 0, 0, 1}(Simplex, Categories) = SimplexCategory.toCat from Mathlib.AlgebraicTopology.SimplexCategory.Basic

''';
    const params = 'X: Simplex, Y: Simplex';
    const objects = 'Carrier(Obj(AsCategory, X))';
    expectMeets(simplices, params, objects, 'Fin(Length(X) + 1)');
    expectMeets(simplices, params, objects, 'Fin(Length(Y) + 1)', meets: false);
  });

  test('a structure built again from its parts is itself', () {
    // `op (unop X)`, where the one inside is only what the whole unfolds to.
    const opposites = '''
extern Opposite(α: Type) → Type = Opposite from Mathlib.Basic.Opposite

extern Op({α: Type}, x: α) → Opposite(α) = Opposite.op from Mathlib.Basic.Opposite

extern Unop({α: Type}, self: Opposite(α)) → α = Opposite.unop from Mathlib.Basic.Opposite projects field 1 of Op

extern Twice({α: Type}, X: Opposite(α)) → Opposite(α) = Foo.twice from Foo.Bar unfolds to Op(Unop(X))

''';
    const params =
        'A: Type, X: Opposite(A), Y: Opposite(A), P: Opposite(A) → Type';
    expectMeets(opposites, params, 'P(Twice(X))', 'P(X)');
    expectMeets(opposites, params, 'P(Twice(X))', 'P(Y)', meets: false);
  });
}
