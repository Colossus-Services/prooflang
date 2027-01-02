// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// What Lean's elaborator sees through in Mathlib's category theory (since
/// 0.144.0): an arrow of a category of functors, of a product or of an
/// opposite category as the type its category defines it to be; functors
/// applied to objects; structures written out and rebuilt; and the implicit
/// binders of a functor's action on arrows.
void main() {
  /// The Lean generated for loose module `M` of [c].
  String leanOf(Compilation c) {
    final env = c.environment;
    return LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
  }

  // Mathlib's categories, functors and natural transformations, as an import
  // declares them.
  const categories = '''
extern class Quiver.{v, u}(V: Type(u)) → Sort(max(u + 1, v + 2)) = Quiver from Mathlib.Combinatorics.Quiver.Basic

extern Hom({V: Type(u)}, self: Quiver.{v, u}(V), a: V, a': V) → Type(v) = Quiver.Hom from Mathlib.Combinatorics.Quiver.Basic

extern class Struct.{v, u}(obj: Type(u)) → Type(max(u, v + 1)) = CategoryTheory.CategoryStruct from Mathlib.CategoryTheory.Category.Basic

extern class Category.{v, u}(obj: Type(u)) → Type(max(u, v + 1)) = CategoryTheory.Category from Mathlib.CategoryTheory.Category.Basic

extern Id({obj: Type(u)}, self: Struct.{v, u}(obj), X: obj) → Hom(X, X) = CategoryTheory.CategoryStruct.id from Mathlib.CategoryTheory.Category.Basic

extern Comp({obj: Type(u)}, self: Struct.{v, u}(obj), {X: obj}, {Y: obj}, {Z: obj}, a: Hom(X, Y), a': Hom(Y, Z)) → Hom(X, Z) = CategoryTheory.CategoryStruct.comp from Mathlib.CategoryTheory.Category.Basic

extern Functor(C: Type(u₁), a: Category.{v₁, u₁}(C), D: Type(u₂), a': Category.{v₂, u₂}(D)) → Type(max(v₁, max(v₂, max(u₁, u₂)))) = CategoryTheory.Functor from Mathlib.CategoryTheory.Functor.Basic

extern FunctorMk({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), obj: C → D, map: {X: C} → {Y: C} → (x: Hom(X, Y)) → Hom(obj(X), obj(Y)), map_id: (∀ X: C: map(Id(X)) = Id(obj(X))), map_comp: (∀ {X: C}: ∀ {Y: C}: ∀ {Z: C}: ∀ f: Hom(X, Y): ∀ g: Hom(Y, Z): map(Comp(f, g)) = Comp(map(f), map(g)))) → Functor(C, D) = CategoryTheory.Functor.mk from Mathlib.CategoryTheory.Functor.Basic

extern Obj({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), self: Functor(C, D), a'': C) → D = CategoryTheory.Functor.obj from Mathlib.CategoryTheory.Functor.Basic projects field 1 of FunctorMk

extern Map({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), self: Functor(C, D), {X: C}, {Y: C}, a'': Hom(X, Y)) → Hom(Obj(self, X), Obj(self, Y)) = CategoryTheory.Functor.map from Mathlib.CategoryTheory.Functor.Basic projects field 2 of FunctorMk

extern NatTrans({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), F: Functor(C, D), G: Functor(C, D)) → Type(max(u₁, v₂)) = CategoryTheory.NatTrans from Mathlib.CategoryTheory.NatTrans

extern App({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), {F: Functor(C, D)}, {G: Functor(C, D)}, self: NatTrans(F, G), X: C) → Hom(Obj(F, X), Obj(G, X)) = CategoryTheory.NatTrans.app from Mathlib.CategoryTheory.NatTrans

extern NatTransMk({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), {F: Functor(C, D)}, {G: Functor(C, D)}, app: (X: C) → Hom(Obj(F, X), Obj(G, X)), naturality: (∀ ⦃X: C⦄: ∀ ⦃Y: C⦄: ∀ f: Hom(X, Y): Comp(Map(F, f), app(Y)) = Comp(app(X), Map(G, f)))) → NatTrans(F, G) = CategoryTheory.NatTrans.mk from Mathlib.CategoryTheory.NatTrans

extern Composed({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), {E: Type(u₃)}, a'': Category.{v₃, u₃}(E), F: Functor(C, D), G: Functor(D, E)) → Functor(C, E) = CategoryTheory.Functor.comp from Mathlib.CategoryTheory.Functor.Basic

extern Const(J: Type(u₁), a: Category.{v₁, u₁}(J), {C: Type(u₂)}, a': Category.{v₂, u₂}(C)) → Functor(C, Functor(J, C)) = CategoryTheory.Functor.const from Mathlib.CategoryTheory.Functor.Const
''';

  // The identity functor written out, and what opposite categories need.
  const opposites =
      '''
$categories
extern IdLaw1.{v₁, u₁}(C: Type(u₁), a: Category.{v₁, u₁}(C), X: C) → (Id(X) = Id(X)) = CategoryTheory.Functor.id._proof_1

extern IdLaw2({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {X: C}, {Y: C}, {Z: C}, f: Hom(X, Y), g: Hom(Y, Z)) → (Comp(f, g) = Comp(f, g)) = CategoryTheory.Functor.id._proof_2

extern IdFunctor(C: Type(u₁), a: Category.{v₁, u₁}(C)) → Functor(C, C) = CategoryTheory.Functor.id from Mathlib.CategoryTheory.Functor.Basic unfolds to FunctorMk((λ X: C ↦ X), (λ {x: C} ↦ λ {x': C} ↦ λ f: Hom(x, x') ↦ f), (λ X: C ↦ IdLaw1(C, X)), (λ {X: C} ↦ λ {Y: C} ↦ λ {Z: C} ↦ λ f: Hom(X, Y) ↦ λ g: Hom(Y, Z) ↦ IdLaw2(f, g)))

extern Opposite(α: Sort(u)) → Sort(max(1, u)) = Opposite from Mathlib.Basic.Opposite

extern Op({α: Sort(u)}, unop: α) → Opposite(α) = Opposite.op from Mathlib.Basic.Opposite

extern Unop({α: Sort(u)}, self: Opposite(α)) → α = Opposite.unop from Mathlib.Basic.Opposite projects field 1 of Op

extern HomOp({V: Type(u_1)}, a: Quiver.{u_2, u_1}(V), {X: V}, {Y: V}, f: Hom(X, Y)) → Hom(Op(Y), Op(X)) = Quiver.Hom.op from Mathlib.Combinatorics.Quiver.Basic unfolds to Op(f)

extern HomUnop({V: Type(u_1)}, a: Quiver.{u_2, u_1}(V), {X: Opposite(V)}, {Y: Opposite(V)}, f: Hom(X, Y)) → Hom(Unop(Y), Unop(X)) = Quiver.Hom.unop from Mathlib.Combinatorics.Quiver.Basic unfolds to Unop(f)
''';

  const cd =
      'C: Type(u₁), a: Category.{v₁, u₁}(C), D: Type(u₂), '
      "a': Category.{v₂, u₂}(D)";

  group('an arrow', () {
    test('between functors is a natural transformation', () {
      expectClean(
        compileOne('''
$categories
theorem t($cd, F: Functor(C, D), G: Functor(C, D), α: Hom(F, G), X: C): App(α, X) = App(α, X)
'''),
      );
    });

    test('is not, under a local category of functors', () {
      final c = compileOne('''
$categories
theorem t($cd, b: Category(Functor(C, D)), F: Functor(C, D), G: Functor(C, D), α: Hom(F, G), X: C): App(α, X) = App(α, X)
''');
      expect(errorCodes(c), contains('PL3001'));
    });

    test('between two arrows of Cat is a transformation of them (0.154.0)', () {
      // `Cat.Hom₂ F G`, whose ends are themselves arrows of `Cat`.
      String given(String local) =>
          '''
$categories
extern Cat → Type(1) = CategoryTheory.Cat from Mathlib.CategoryTheory.Category.Cat

extern catCategory → Category.{0, 1}(Cat) = CategoryTheory.Cat.category from Mathlib.CategoryTheory.Category.Cat

extern Between({C: Cat}, {D: Cat}, F: Hom(C, D), G: Hom(C, D)) → Type = CategoryTheory.Cat.Hom₂ from Mathlib.CategoryTheory.Category.Cat

extern arrows({C: Cat}, {D: Cat}) → Category.{0, 0}(Hom(C, D)) = CategoryTheory.Cat.Hom.instCategory from Mathlib.CategoryTheory.Category.Cat

theorem t(C: Cat, D: Cat$local, F: Hom(C, D), G: Hom(C, D), η: Hom(F, G), k: (θ: Between(F, G)) → ℕ): k(η) = 0
''';
      expectClean(compileOne(given('')));
      expect(
        errorCodes(compileOne(given(', b: Category.{0, 0}(Hom(C, D))'))),
        contains('PL3001'),
      );
    });

    test('of Cat is so in any category of them left to search (0.160.0)', () {
      // A functor of bicategories takes a quiver of each `X ⟶ Y`, which the
      // text leaves out: what it gives is an arrow in that one, `_ X Y`.
      String given(String quivers) =>
          '''
$categories
extern Cat → Type(1) = CategoryTheory.Cat from Mathlib.CategoryTheory.Category.Cat

extern catCategory → Category.{0, 1}(Cat) = CategoryTheory.Cat.category from Mathlib.CategoryTheory.Category.Cat

extern Between({C: Cat}, {D: Cat}, F: Hom(C, D), G: Hom(C, D)) → Type = CategoryTheory.Cat.Hom₂ from Mathlib.CategoryTheory.Category.Cat

extern arrows({C: Cat}, {D: Cat}) → Category.{0, 0}(Hom(C, D)) = CategoryTheory.Cat.Hom.instCategory from Mathlib.CategoryTheory.Category.Cat

extern Given({B: Type(u)}, b: Category.{v, u}(B), q: (X: B) → (Y: B) → Quiver.{w, v}(Hom(X, Y)), {X: B}, {Y: B}, F: Hom(X, Y), G: Hom(X, Y)) → Hom{q(X, Y)}(F, G) = Foo.given from Foo.Bar

theorem t(C: Cat, D: Cat, F: Hom(C, D), G: Hom(C, D)$quivers, k: (θ: Between(F, G)) → ℕ): k(Given(F, G)) = 0
''';
      expectClean(compileOne(given('')));
      expect(
        errorCodes(compileOne(given(', b: Category.{0, 0}(Hom(C, D))'))),
        contains('PL3001'),
      );
    });

    test('between other objects is not', () {
      final c = compileOne('''
$categories
theorem t($cd, X: C, Y: C, α: Hom(X, Y)): App(α, X) = App(α, X)
''');
      expect(errorCodes(c), contains('PL3001'));
    });

    test("of an equalizer's shape is one of its two (0.145.0)", () {
      const shape =
          'extern Shape → Type = CategoryTheory.Limits.WalkingParallelPair\n'
          'extern Zero → Shape = '
          'CategoryTheory.Limits.WalkingParallelPair.zero\n'
          'extern One → Shape = CategoryTheory.Limits.WalkingParallelPair.one\n'
          'extern ShapeHom(a: Shape, b: Shape) → Type = '
          'CategoryTheory.Limits.WalkingParallelPairHom\n'
          'extern Left → ShapeHom(Zero, One) = '
          'CategoryTheory.Limits.WalkingParallelPairHom.left\n';
      String mapped(String local) =>
          '$categories\n${shape}theorem t(D: Type(u₂), '
          "a': Category.{v₂, u₂}(D)$local, F: Functor(Shape, D), "
          'k: (X: D) → (Y: D) → Hom(X, Y) → ℕ): '
          'k(Obj(F, Zero), Obj(F, One), Map(F, Left)) = 0\n';
      expectClean(compileOne(mapped('')));
      // Under a local category of the shape it is another arrow.
      expect(
        errorCodes(compileOne(mapped(', a: Category.{0, 0}(Shape)'))),
        contains('PL3001'),
      );
    });

    test('of a product category is a pair of arrows', () {
      expectClean(
        compileOne('''
$categories
theorem t($cd, p: C × D, q: C × D, f: Hom(p, q), k: (g: Hom(p.1, q.1)) → ℕ): k(f.1) = 0
'''),
      );
    });

    test('of a product with a local category has no components', () {
      final c = compileOne('''
$categories
theorem t($cd, b: Category(C × D), p: C × D, q: C × D, f: Hom(p, q), k: (g: Hom(p.1, q.1)) → ℕ): k(f.1) = 0
''');
      expect(errorCodes(c), contains('PL3006'));
    });

    test('of an opposite category is the opposite of one the other way', () {
      // `HomOp`'s and `HomUnop`'s own unfoldings, and one written out.
      expectClean(
        compileOne('''
$opposites
theorem t(C: Type(u), a: Category.{v, u}(C), X: C, Y: C, f: Hom(X, Y), k: (g: Hom(Op(Y), Op(X))) → ℕ): k(Op(f)) = 0
'''),
      );
      final wrongWay = compileOne('''
$opposites
theorem t(C: Type(u), a: Category.{v, u}(C), X: C, Y: C, f: Hom(X, Y), k: (g: Hom(Op(X), Op(Y))) → ℕ): k(Op(f)) = 0
''');
      expect(errorCodes(wrongWay), contains('PL3001'));
    });
  });

  group('objects over another (0.147.0)', () {
    // `Over X` is a type of comma objects, with a category of its own that
    // Mathlib builds from theirs.
    const over =
        '''
$opposites
extern PUnit.{u} → Sort(u) = PUnit from Init.Prelude

extern Discrete(α: Type(u₁)) → Type(u₁) = CategoryTheory.Discrete from Mathlib.CategoryTheory.Discrete.Basic

extern discrete(α: Type(u₁)) → Category.{u₁, u₁}(Discrete(α)) = CategoryTheory.discreteCategory from Mathlib.CategoryTheory.Discrete.Basic

extern At({C: Type(u)}, a: Category.{v, u}(C), X: C) → Functor(Discrete(PUnit.{1}), C) = CategoryTheory.Functor.fromPUnit from Mathlib.CategoryTheory.PUnit

extern Comma({A: Type(u₁)}, a: Category.{v₁, u₁}(A), {B: Type(u₂)}, a': Category.{v₂, u₂}(B), {T: Type(u₃)}, a'': Category.{v₃, u₃}(T), L: Functor(A, T), R: Functor(B, T)) → Type(max(u₁, max(u₂, v₃))) = CategoryTheory.Comma from Mathlib.CategoryTheory.Comma.Basic

extern CommaMk({A: Type(u₁)}, a: Category.{v₁, u₁}(A), {B: Type(u₂)}, a': Category.{v₂, u₂}(B), {T: Type(u₃)}, a'': Category.{v₃, u₃}(T), {L: Functor(A, T)}, {R: Functor(B, T)}, left: A, right: B, hom: Hom(Obj(L, left), Obj(R, right))) → Comma(L, R) = CategoryTheory.Comma.mk from Mathlib.CategoryTheory.Comma.Basic

extern Left({A: Type(u₁)}, a: Category.{v₁, u₁}(A), {B: Type(u₂)}, a': Category.{v₂, u₂}(B), {T: Type(u₃)}, a'': Category.{v₃, u₃}(T), {L: Functor(A, T)}, {R: Functor(B, T)}, self: Comma(L, R)) → A = CategoryTheory.Comma.left from Mathlib.CategoryTheory.Comma.Basic projects field 1 of CommaMk

extern Right({A: Type(u₁)}, a: Category.{v₁, u₁}(A), {B: Type(u₂)}, a': Category.{v₂, u₂}(B), {T: Type(u₃)}, a'': Category.{v₃, u₃}(T), {L: Functor(A, T)}, {R: Functor(B, T)}, self: Comma(L, R)) → B = CategoryTheory.Comma.right from Mathlib.CategoryTheory.Comma.Basic projects field 2 of CommaMk

extern CommaCategory({A: Type(u₁)}, a: Category.{v₁, u₁}(A), {B: Type(u₂)}, a': Category.{v₂, u₂}(B), {T: Type(u₃)}, a'': Category.{v₃, u₃}(T), {L: Functor(A, T)}, {R: Functor(B, T)}) → Category.{max(v₁, v₂), max(u₁, max(u₂, v₃))}(Comma(L, R)) = CategoryTheory.commaCategory from Mathlib.CategoryTheory.Comma.Basic

extern CommaMorphism({A: Type(u₁)}, a: Category.{v₁, u₁}(A), {B: Type(u₂)}, a': Category.{v₂, u₂}(B), {T: Type(u₃)}, a'': Category.{v₃, u₃}(T), {L: Functor(A, T)}, {R: Functor(B, T)}, X: Comma(L, R), Y: Comma(L, R)) → Type(max(v₁, v₂)) = CategoryTheory.CommaMorphism from Mathlib.CategoryTheory.Comma.Basic

extern Over({T: Type(u)}, a: Category.{v, u}(T), X: T) → Type(max(u, v)) = CategoryTheory.Over from Mathlib.CategoryTheory.Comma.Over.Basic unfolds to Comma(IdFunctor(T), At(X))

extern OverCategory({T: Type(u)}, a: Category.{v, u}(T), {X: T}) → Category.{v, max(u, v)}(Over(X)) = CategoryTheory.instCategoryOver from Mathlib.CategoryTheory.Comma.Over.Basic

extern Other({T: Type(u)}, a: Category.{v, u}(T), {X: T}) → Category.{v, max(u, v)}(Over(X)) = Foo.other from Foo
''';

    String functors(String given) =>
        '''
$over
theorem t(T: Type(u), a: Category.{v, u}(T), X: T, F: Functor(Over(X)){$given{X := X}}(T), k: (G: Functor(Comma(IdFunctor(T), At(X))){CommaCategory{L := IdFunctor(T), R := At(X)}}(T)) → ℕ): k(F) = 0
''';

    test('have the category of the comma objects they are', () {
      expectClean(compileOne(functors('OverCategory')));
    });

    test('and an instance not of Mathlib\'s is another', () {
      expect(errorCodes(compileOne(functors('Other'))), contains('PL3001'));
    });

    test('their arrows are comma morphisms', () {
      String given(String ends) =>
          '''
$over
theorem t(T: Type(u), a: Category.{v, u}(T), X: T, Y: Over(X), Z: Over(X), f: Hom(Y, Z), k: (g: CommaMorphism{L := IdFunctor(T), R := At(X)}($ends)) → ℕ): k(f) = 0
''';
      expectClean(compileOne(given('Y, Z')));
      expect(errorCodes(compileOne(given('Z, Y'))), contains('PL3001'));
    });

    test('have one object on the right, which any two are', () {
      // `𝟙 Y.right` is an arrow `Y.right ⟶ Z.right` (`Over.homMk`).
      expectClean(
        compileOne('''
$over
theorem t(T: Type(u), a: Category.{v, u}(T), X: T, Y: Over(X), Z: Over(X), k: (g: Hom(Right(Y), Right(Z))) → ℕ): k(Id(Right(Y))) = 0
'''),
      );
      // Not on the left, whose type has as many as `T`.
      expect(
        errorCodes(
          compileOne('''
$over
theorem t(T: Type(u), a: Category.{v, u}(T), X: T, Y: Over(X), Z: Over(X), k: (g: Hom(Left(Y), Left(Z))) → ℕ): k(Id(Left(Y))) = 0
'''),
        ),
        contains('PL3001'),
      );
    });

    test('an arrow between them takes its ends from the expected one', () {
      // `Over.homMk (f : U.left ⟶ V.left) : U ⟶ V` at `f : A ⟶ B`: `A` is
      // the `left` of many objects, and of the one expected.
      const object = 'CommaMk{L := IdFunctor(T), R := At(X)}(A, j, p)';
      expectClean(
        compileOne('''
$over
extern homMk({T: Type(u)}, a: Category.{v, u}(T), {X: T}, {U: Over(X)}, {V: Over(X)}, f: Hom(Left(U), Left(V))) → Hom(U, V) = CategoryTheory.Over.homMk from Mathlib.CategoryTheory.Comma.Over.Basic

theorem t(T: Type(u), a: Category.{v, u}(T), X: T, A: T, j: Discrete(PUnit.{1}), p: Hom(Obj(IdFunctor(T), A), Obj(At(X), j)), f: Hom(A, A), k: (g: Hom(($object: Over(X)), ($object: Over(X)))) → ℕ): k(homMk(f)) = 0
'''),
      );
    });

    test('the constant functor gives its object', () {
      String given(String object) =>
          '''
$over
theorem t(T: Type(u), a: Category.{v, u}(T), X: T, Y: T, j: Discrete(PUnit.{1}), f: Hom(Y, Obj(At(X), j)), k: (g: Hom(Y, $object)) → ℕ): k(f) = 0
''';
      expectClean(compileOne(given('X')));
      expect(errorCodes(compileOne(given('Y'))), contains('PL3001'));
    });
  });

  test(
    "a pullback's diagram has its three objects and two arrows (0.154.0)",
    () {
      // `(cospan f g).obj .left` is `X`, for `f : X ⟶ Z` and `g : Y ⟶ Z`.
      String given(String at, String object) =>
          '''
$categories
extern Points → Type = CategoryTheory.Limits.WalkingCospan

extern LeftPoint → Points = CategoryTheory.Limits.WalkingCospan.left

extern RightPoint → Points = CategoryTheory.Limits.WalkingCospan.right

extern Centre → Points = CategoryTheory.Limits.WalkingCospan.one

extern points → Category.{0, 0}(Points) = CategoryTheory.Limits.WidePullbackShape.category

extern Inl → Hom(LeftPoint, Centre) = CategoryTheory.Limits.WalkingCospan.Hom.inl

extern Cospan({C: Type(u)}, a: Category.{v, u}(C), {X: C}, {Y: C}, {Z: C}, f: Hom(X, Z), g: Hom(Y, Z)) → Functor(Points, C) = CategoryTheory.Limits.cospan

theorem t(C: Type(u), a: Category.{v, u}(C), X: C, Y: C, Z: C, f: Hom(X, Z), g: Hom(Y, Z), h: Hom(Obj(Cospan(f, g), $at), Z), k: (r: Hom($object, Z)) → ℕ): k(h) = 0

theorem u(C: Type(u), a: Category.{v, u}(C), X: C, Y: C, Z: C, f: Hom(X, Z), g: Hom(Y, Z), k: (r: Hom(X, Z)) → ℕ): k(Map(Cospan(f, g), Inl)) = 0
''';
      expectClean(compileOne(given('LeftPoint', 'X')));
      expectClean(compileOne(given('RightPoint', 'Y')));
      expectClean(compileOne(given('Centre', 'Z')));
      expect(
        errorCodes(compileOne(given('LeftPoint', 'Y'))),
        contains('PL3001'),
      );
    },
  );

  test('a fork made of an arrow starts where it does (0.154.0)', () {
    // The point of `Fork.ofι i w` is `P`, for `i : P ⟶ X`, and its arrow `i`.
    String given(String theorem) =>
        '''
$categories
extern Pair → Type = CategoryTheory.Limits.WalkingParallelPair

extern First → Pair = CategoryTheory.Limits.WalkingParallelPair.zero

extern pairs → Category.{0, 0}(Pair) = CategoryTheory.Limits.walkingParallelPairHomCategory

extern Diagram({C: Type(u)}, a: Category.{v, u}(C), {X: C}, {Y: C}, f: Hom(X, Y), g: Hom(X, Y)) → Functor(Pair, C) = CategoryTheory.Limits.parallelPair

extern Cone({J: Type(u₁)}, a: Category.{v₁, u₁}(J), {C: Type(u₂)}, b: Category.{v₂, u₂}(C), F: Functor(J, C)) → Type(max(u₂, v₂)) = CategoryTheory.Limits.Cone

extern Point({J: Type(u₁)}, a: Category.{v₁, u₁}(J), {C: Type(u₂)}, b: Category.{v₂, u₂}(C), {F: Functor(J, C)}, self: Cone(F)) → C = CategoryTheory.Limits.Cone.pt

extern Made({C: Type(u)}, {X: C}, {Y: C}, a: Category.{v, u}(C), {f: Hom(X, Y)}, {g: Hom(X, Y)}, {P: C}, i: Hom(P, X), w: Comp(i, f) = Comp(i, g)) → Cone(Diagram(f, g)) = CategoryTheory.Limits.Fork.ofι

theorem t(C: Type(u), a: Category.{v, u}(C), X: C, Y: C, P: C, Q: C, f: Hom(X, Y), g: Hom(X, Y), i: Hom(P, X), w: Comp(i, f) = Comp(i, g), h: Hom(P, Q), k: (r: Hom(Point(Made(i, w)), Q)) → ℕ, l: (r: Hom(Q, Point(Made(i, w)))) → ℕ): $theorem
''';
    expectClean(compileOne(given('k(h) = 0')));
    expect(errorCodes(compileOne(given('l(h) = 0'))), contains('PL3001'));
  });

  test('an arrow of monoid objects is a morphism of them (0.147.0)', () {
    String given(String instance) =>
        '''
$categories
extern MonoidObjects(C: Type(u), a: Category.{v, u}(C)) → Type(max(u, v)) = CategoryTheory.Mon from Mathlib.CategoryTheory.Monoidal.Mon

extern MonoidHom({C: Type(u)}, a: Category.{v, u}(C), M: MonoidObjects(C), N: MonoidObjects(C)) → Type(v) = CategoryTheory.Mon.Hom from Mathlib.CategoryTheory.Monoidal.Mon

extern monoidCategory({C: Type(u)}, a: Category.{v, u}(C)) → Category.{v, max(u, v)}(MonoidObjects(C)) = CategoryTheory.Mon.instCategory from Mathlib.CategoryTheory.Monoidal.Mon

theorem t(C: Type(u), a: Category.{v, u}(C)$instance, M: MonoidObjects(C), N: MonoidObjects(C), f: Hom(M, N), k: (g: MonoidHom(M, N)) → ℕ): k(f) = 0
''';
    expectClean(compileOne(given('')));
    expect(
      errorCodes(compileOne(given(', b: Category(MonoidObjects(C))'))),
      contains('PL3001'),
    );
  });

  group('a functor applied to an object', () {
    test('a composition, a constant functor', () {
      expectClean(
        compileOne('''
$categories
theorem t($cd, F: Functor(C, D), G: Functor(D, C), X: C, f: Hom(Obj(Composed(F, G), X), X), k: (g: Hom(Obj(G, Obj(F, X)), X)) → ℕ): k(f) = 0

theorem u($cd, X: D, Y: D, j: C, f: Hom(Obj(Obj(Const(C), X), j), Y), k: (g: Hom(X, Y)) → ℕ): k(f) = 0
'''),
      );
    });

    test('a composition the other way is not', () {
      final c = compileOne('''
$categories
theorem t(C: Type(u), a: Category.{v, u}(C), F: Functor(C, C), G: Functor(C, C), X: C, f: Hom(Obj(Composed(F, G), X), X), k: (g: Hom(Obj(F, Obj(G, X)), X)) → ℕ): k(f) = 0
''');
      expect(errorCodes(c), contains('PL3001'));
    });

    test('one that unfolds to its constructor', () {
      expectClean(
        compileOne('''
$opposites
theorem t(C: Type(u), a: Category.{v, u}(C), X: C, Y: C, f: Hom(Obj(IdFunctor(C), X), Y), k: (g: Hom(X, Y)) → ℕ): k(f) = 0
'''),
      );
    });
  });

  group('equal by definition, written otherwise (0.149.0):', () {
    const composites =
        '''
$opposites
extern oppositeCategory({C: Type(u)}, a: Category.{v, u}(C)) → Category.{v, u}(Opposite(C)) = CategoryTheory.Category.opposite from Mathlib.CategoryTheory.Opposites

extern Then({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), {E: Type(u₃)}, a'': Category.{v₃, u₃}(E), F: Functor(C, D), G: Functor(D, E)) → Functor(C, E) = CategoryTheory.Functor.comp from Mathlib.CategoryTheory.Functor.Basic unfolds to FunctorMk((λ X: C ↦ Obj(G, Obj(F, X))), (λ {x: C} ↦ λ {x': C} ↦ λ f: Hom(x, x') ↦ Map(G, Map(F, f))), _, _)

extern OpFunctor({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), F: Functor(C, D)) → Functor(Opposite(C), Opposite(D)) = CategoryTheory.Functor.op from Mathlib.CategoryTheory.Opposites unfolds to FunctorMk((λ X: Opposite(C) ↦ Op(Obj(F, Unop(X)))), (λ {x: Opposite(C)} ↦ λ {x': Opposite(C)} ↦ λ f: Hom(x, x') ↦ HomOp(Map(F, HomUnop(f)))), _, _)
''';

    // Whether a `P` of [given] is taken where one of [expected] is due, `P`
    // being of a [type], with [locals] declared.
    Compilation meeting(
      String given,
      String expected, {
      required String type,
      required String locals,
    }) => compileOne(
      '$composites\n'
      'theorem t($locals, P: (z: $type) → Type, h: P($given), '
      'k: (p: P($expected)) → ℕ): k(h) = 0\n',
    );

    group('functors', () {
      const locals =
          "C: Type(u₁), a: Category.{v₁, u₁}(C), D: Type(u₂), "
          "a': Category.{v₂, u₂}(D), F: Functor(C, D), G: Functor(C, D)";
      Compilation functors(String given, String expected) =>
          meeting(given, expected, type: 'Functor(C, D)', locals: locals);

      test('one composed with an identity is itself', () {
        expectClean(functors('Then(F, IdFunctor(D))', 'F'));
        expectClean(functors('F', 'Then(IdFunctor(C), F)'));
      });

      test('it is no other', () {
        expect(
          errorCodes(functors('Then(F, IdFunctor(D))', 'G')),
          contains('PL3001'),
        );
      });

      test('one that agrees on objects alone is another', () {
        // `F`'s objects, and a map of arrows that need not be `F`'s.
        String arrows(String name) =>
            '$name: {X: C} → {Y: C} → (x: Hom(X, Y)) → '
            'Hom(Obj(F, X), Obj(F, Y))';
        const written = "FunctorMk((λ X: C ↦ Obj(F, X)), m, i, c)";
        final c = compileOne(
          '$composites\n'
          'theorem t($locals, ${arrows('m')}, '
          'i: (∀ X: C: m(Id(X)) = Id(Obj(F, X))), '
          'c: (∀ {X: C}: ∀ {Y: C}: ∀ {Z: C}: ∀ f: Hom(X, Y): '
          '∀ g: Hom(Y, Z): m(Comp(f, g)) = Comp(m(f), m(g))), '
          'P: (z: Functor(C, D)) → Type, h: P($written), '
          'k: (p: P(F)) → ℕ): k(h) = 0\n',
        );
        expect(errorCodes(c), ['PL3001']);
      });

      test("a composite's opposite is the opposites' composite", () {
        // Its arrows are compared too: more unfoldings than one comparison
        // may make, when each constant's partial applications were tried.
        const locals =
            "C: Type(u₁), a: Category.{v₁, u₁}(C), D: Type(u₂), "
            "a': Category.{v₂, u₂}(D), E: Type(u₃), "
            "a'': Category.{v₃, u₃}(E), F: Functor(C, D), G: Functor(D, E)";
        const type = 'Functor(Opposite(C), Opposite(E))';
        expectClean(
          meeting(
            'OpFunctor(Then(F, G))',
            'Then(OpFunctor(F), OpFunctor(G))',
            type: type,
            locals: locals,
          ),
        );
        expect(
          errorCodes(
            meeting(
              'OpFunctor(Then(F, G))',
              'Then(OpFunctor(F), OpFunctor(H))',
              type: type,
              locals: '$locals, H: Functor(D, E)',
            ),
          ),
          contains('PL3001'),
        );
      });
    });

    group('compositions of functors (0.150.0)', () {
      const locals =
          'A: Type(u₁), a: Category.{v₁, u₁}(A), B: Type(u₂), '
          'b: Category.{v₂, u₂}(B), C: Type(u₃), c: Category.{v₃, u₃}(C), '
          'D: Type(u₄), d: Category.{v₄, u₄}(D), F: Functor(A, B), '
          'G: Functor(B, C), H: Functor(C, D), K: Functor(C, D)';

      // `Composed` does not say what it unfolds to, `Then` does.
      for (final then in ['Composed', 'Then']) {
        test('$then: associate', () {
          Compilation composites(String last) => meeting(
            '$then($then(F, G), H)',
            '$then(F, $then(G, $last))',
            type: 'Functor(A, D)',
            locals: locals,
          );
          expectClean(composites('H'));
          expect(errorCodes(composites('K')), contains('PL3001'));
        });

        test("$then: an arrow's image is the images'", () {
          Compilation images(String second) => meeting(
            'Map($then(G, H), f)',
            'Map($second, Map(G, f))',
            type: 'Hom(Obj(H, Obj(G, X)), Obj(H, Obj(G, Y)))',
            locals: '$locals, X: B, Y: B, f: Hom(X, Y), M: Functor(C, D)',
          );
          expectClean(images('H'));
          expect(errorCodes(images('K')), contains('PL3001'));
        });
      }
    });

    test('a natural transformation is its components (0.150.0)', () {
      const locals =
          "C: Type(u₁), a: Category.{v₁, u₁}(C), D: Type(u₂), "
          "a': Category.{v₂, u₂}(D), F: Functor(C, D), G: Functor(C, D), "
          'α: NatTrans(F, G), β: NatTrans(F, G), '
          'n: (∀ ⦃X: C⦄: ∀ ⦃Y: C⦄: ∀ f: Hom(X, Y): '
          'Comp(Map(F, f), App(α, Y)) = Comp(App(α, X), Map(G, f)))';
      Compilation transformations(String expected) => meeting(
        'NatTransMk((λ X: C ↦ App(α, X)), n)',
        expected,
        type: 'NatTrans(F, G)',
        locals: locals,
      );
      expectClean(transformations('α'));
      expect(errorCodes(transformations('β')), contains('PL3001'));
    });

    test('an arrow of a discrete category is an equation (0.150.0)', () {
      const discrete = '''
extern Discrete(α: Type(u₁)) → Type(u₁) = CategoryTheory.Discrete

extern DiscreteMk({α: Type(u₁)}, as: α) → Discrete(α) = CategoryTheory.Discrete.mk

extern As({α: Type(u₁)}, self: Discrete(α)) → α = CategoryTheory.Discrete.as projects field 1 of DiscreteMk

extern discrete(α: Type(u₁)) → Category.{u₁, u₁}(Discrete(α)) = CategoryTheory.discreteCategory

extern Equation({α: Type(u₁)}, a: α, b: α) → Type(u₁) = CategoryTheory.Discrete.Hom
''';
      Compilation equations(String last, {String local = ''}) => compileOne(
        '$categories\n${discrete}theorem t(A: Type(u)$local, '
        'x: Discrete(A), y: Discrete(A), z: Discrete(A), f: Hom(x, y), '
        'k: (e: Equation(As(x), As($last))) → ℕ): k(f) = 0\n',
      );
      expectClean(equations('y'));
      expect(errorCodes(equations('z')), contains('PL3001'));
      // Under a local category it is another arrow.
      expect(
        errorCodes(equations('y', local: ', c: Category(Discrete(A))')),
        contains('PL3001'),
      );
    });

    test(
      "an arrow is what Mathlib names after its objects' type (0.150.0)",
      () {
        // `Bicone`'s arrows are `BiconeMorphism`, unless a local category says
        // otherwise.
        Compilation bicones(String local) => compileOne('''
$categories
extern Bicone → Type = CategoryTheory.Limits.Bicone

extern Morphism(a: Bicone, b: Bicone) → Type = CategoryTheory.Limits.BiconeMorphism

theorem t(${local}x: Bicone, y: Bicone, f: Hom(x, y), k: (e: Morphism(x, y)) → ℕ): k(f) = 0
''');
        expectClean(bicones(''));
        expect(
          errorCodes(bicones('c: Category.{0, 0}(Bicone), ')),
          contains('PL3001'),
        );
      },
    );

    group('pairs', () {
      test('a component of one that unfolds to a pair (0.150.0)', () {
        const swap =
            'extern Pair({α: Type(u)}, {β: Type(v)}, fst: α, snd: β) → α × β = '
            'Prod.mk\n'
            'extern Swap({α: Type(u)}, {β: Type(v)}, p: α × β) → β × α = '
            'Prod.swap unfolds to Pair(p.2, p.1)\n';
        Compilation components(String expected) => compileOne(
          '$categories\n${swap}theorem t(A: Type(u), B: Type(v), x: A × B, '
          'P: (z: B) → Type, h: P(Swap(x).1), y: B, '
          'k: (p: P($expected)) → ℕ): k(h) = 0\n',
        );
        expectClean(components('x.2'));
        expect(errorCodes(components('y')), contains('PL3001'));
      });

      Compilation pairs(String given, String expected) => meeting(
        given,
        expected,
        type: 'A × B',
        locals: 'A: Type(u), B: Type(v), x: A × B, y: A × B',
      );

      test('one rebuilt from its components is itself', () {
        expectClean(pairs('(x.1, x.2)', 'x'));
        expectClean(pairs('x', '(x.1, x.2)'));
      });

      test("one with another's component is another", () {
        expect(errorCodes(pairs('(x.1, y.2)', 'x')), contains('PL3001'));
        expect(errorCodes(pairs('(y.1, x.2)', 'x')), contains('PL3001'));
      });
    });

    group('arrows of an opposite category', () {
      const objects = 'C: Type(u), a: Category.{v, u}(C), X: C, Y: C, Z: C';

      test('an identity is the opposite of one', () {
        Compilation identities(String object) => meeting(
          'Id(Op(X))',
          'HomOp(Id($object))',
          type: 'Hom(Op(X), Op(X))',
          locals: '$objects, e: Hom(X, X)',
        );
        expectClean(identities('X'));
        final other = meeting(
          'Id(Op(X))',
          'HomOp(e)',
          type: 'Hom(Op(X), Op(X))',
          locals: '$objects, e: Hom(X, X)',
        );
        expect(errorCodes(other), contains('PL3001'));
      });

      test('a composition is the opposite of one the other way', () {
        Compilation compositions(String second) => meeting(
          'Comp(HomOp(g), HomOp(f))',
          'HomOp(Comp(f, $second))',
          type: 'Hom(Op(Z), Op(X))',
          locals: '$objects, f: Hom(X, Y), g: Hom(Y, Z), other: Hom(Y, Z)',
        );
        expectClean(compositions('g'));
        expect(errorCodes(compositions('other')), contains('PL3001'));
      });

      test('an identity read back from the opposite is an identity', () {
        Compilation identities(String expected) => meeting(
          'HomUnop(Id(Op(X)))',
          expected,
          type: 'Hom(X, X)',
          locals: '$objects, e: Hom(X, X)',
        );
        expectClean(identities('Id(X)'));
        expect(errorCodes(identities('e')), contains('PL3001'));
      });
    });
  });

  group('the order of `Fin n` is the natural numbers\' (0.149.0)', () {
    // A proof of [given] where one of [expected] is due.
    Compilation orders(String given, String expected) => compileOne('''
extern Fin(n: ℕ) → Type = Fin from Init.Prelude

extern FinMk({n: ℕ}, val ∈ ℕ, isLt: val < n) → Fin(n) = Fin.mk from Init.Prelude

extern instLEFin({n: ℕ}) → LE(Fin(n)) = instLEFin from Init.Prelude

theorem t(j ∈ ℕ, l: j < 4, h: $given, k: (p: $expected) → ℕ): k(h) = 0
''');

    test('between numerals below `n`', () {
      // Of a stated type: a bare numeral's is settled after the comparison.
      expectClean(orders('(1: ℕ) ≤ 2', '(1: Fin(4)) ≤ (2: Fin(4))'));
      expectClean(orders('(1: ℕ) ≤ 1 + 1', '(1: Fin(4)) ≤ (2: Fin(4))'));
    });

    test('and elements written out', () {
      expectClean(orders('j ≤ 2', 'FinMk(j, l) ≤ (2: Fin(4))'));
    });

    test('but not of other numbers, nor of one reduced modulo `n`', () {
      expect(
        errorCodes(orders('(1: ℕ) ≤ 3', '(1: Fin(4)) ≤ (2: Fin(4))')),
        contains('PL3001'),
      );
      // `5` is `1` in `Fin 4`.
      expect(
        errorCodes(orders('(2: ℕ) ≤ 5', '(2: Fin(4)) ≤ (5: Fin(4))')),
        contains('PL3001'),
      );
    });
  });

  group('a projection of a field that is a function', () {
    test('takes the field\'s arguments after the structure', () {
      final c = compileOne(categories);
      expectClean(c);
      final obj = declNamed(c, 'M', 'Obj') as IrExtern;
      final map = declNamed(c, 'M', 'Map') as IrExtern;
      expect(
        obj.projection,
        const IrExternProjection(ConstRef('M', 'FunctorMk'), 0, arguments: 1),
      );
      expect(obj.projection!.structureParams(obj.params.length), 4);
      expect(map.projection!.arguments, 3);
    });

    test("Lean checks it whole: `@map`, not `map` with its `X` filled", () {
      final c = compileOne(categories);
      final lean = leanOf(c);
      expect(lean, contains('@CategoryTheory.Functor.obj C a D a\''));
      expect(lean, contains('= @map :='));
    });
  });

  group('a structure', () {
    test('rebuilt from its own fields is itself', () {
      expectClean(
        compileOne('''
$opposites
theorem t(C: Type(u), X: Opposite(C), P: (Y: Opposite(C)) → Type, h: P(Op(Unop(X))), k: (p: P(X)) → ℕ): k(h) = 0
'''),
      );
      final other = compileOne('''
$opposites
theorem t(C: Type(u), X: Opposite(C), Y: Opposite(C), P: (Y: Opposite(C)) → Type, h: P(Op(Unop(Y))), k: (p: P(X)) → ℕ): k(h) = 0
''');
      expect(errorCodes(other), contains('PL3001'));
    });

    // `FunctorMk` at the same data and other proofs, and at other data.
    String functors(String obj) =>
        '''
$categories
theorem t(C: Type(u), a: Category.{v, u}(C), F: Functor(C, C), G: Functor(C, C), m: {X: C} → {Y: C} → (x: Hom(X, Y)) → Hom(Obj(F, X), Obj(F, Y)), n: {X: C} → {Y: C} → (x: Hom(X, Y)) → Hom(Obj(G, X), Obj(G, Y)), i: (∀ X: C: m(Id(X)) = Id(Obj(F, X))), i': (∀ X: C: m(Id(X)) = Id(Obj(F, X))), j: (∀ X: C: n(Id(X)) = Id(Obj(G, X))), c: (∀ {X: C}: ∀ {Y: C}: ∀ {Z: C}: ∀ f: Hom(X, Y): ∀ g: Hom(Y, Z): m(Comp(f, g)) = Comp(m(f), m(g))), d: (∀ {X: C}: ∀ {Y: C}: ∀ {Z: C}: ∀ f: Hom(X, Y): ∀ g: Hom(Y, Z): n(Comp(f, g)) = Comp(n(f), n(g))), P: (H: Functor(C, C)) → Type, h: P(FunctorMk((λ X: C ↦ Obj(F, X)), m, i, c)), k: (p: P($obj)) → ℕ): k(h) = 0
''';

    test('of the same data is one, whatever its proofs', () {
      expectClean(
        compileOne(functors("FunctorMk((λ X: C ↦ Obj(F, X)), m, i', c)")),
      );
    });

    test('of other data is another', () {
      final c = compileOne(
        functors('FunctorMk((λ X: C ↦ Obj(G, X)), n, j, d)'),
      );
      expect(errorCodes(c), contains('PL3001'));
    });
  });

  group('an implicit λ binder', () {
    const source = '''
module M

definition f(g: {α: Type} → (x: α) → α) → ℕ: g(0)

definition a() → ℕ: f(λ {α: Type} ↦ λ x: α ↦ x)
''';

    test('is the implicit binder of its type', () {
      final c = compileSources({'proj/M.prooflang': source});
      expectClean(c);
      final value = (declNamed(c, 'M', 'a') as IrDefinition).value;
      final lambda = appSpine(value).$2.single as IrLam;
      expect(lambda.binder.info, BinderInfo.implicit);
      expect((lambda.body as IrLam).binder.info, BinderInfo.explicit);
      expect(leanOf(c), contains('fun {α : Type}'));
    });

    test('prints as it is read, strict too', () {
      for (final binder in ['{α: Type}', '⦃α: Type⦄', '{α, β: Type}']) {
        final c = compileOne(
          'definition f(n ∈ ℕ) → ℕ: n\n\n'
          'theorem t(k ∈ ℕ): (λ $binder ↦ k) = (λ $binder ↦ k)\n',
        );
        final module = c.graph['M']!.parsed.module;
        final printed = const AstPrinter().printModule(module);
        expect(printed, contains('λ $binder ↦ k'));
        final again = compileSources({'proj/M.prooflang': printed});
        expect(
          dumpAst(again.graph['M']!.parsed.module, includeSpans: false),
          dumpAst(module, includeSpans: false),
        );
      }
    });

    test('states its type', () {
      final c = compileOne('definition f() → ℕ: (λ {n} ↦ n)\n');
      expect(c.hasErrors, isTrue);
      expect(
        c.diagnostics.expand((d) => d.hints).join('\n'),
        contains('write `λ {x: α} ↦ b`'),
      );
    });
  });

  test('a call leaving an implicit argument is a function of `⦃x⦄`', () {
    const law =
        'extern Law($cd, F: Functor(C, D), {X: C}, {Y: C}, f: Hom(X, Y)) → '
        '(Comp(Map(F, f), Id(Obj(F, Y))) = Comp(Id(Obj(F, X)), Map(F, f))) = '
        'CategoryTheory.NatTrans.id._proof_2';
    final c = compileOne('''
$categories
$law

theorem t($cd, F: Functor(C, D), k: (α: NatTrans(F, F)) → ℕ): k(NatTransMk((λ X: C ↦ Id(Obj(F, X))), Law(C, D, F))) = 0
''');
    expectClean(c);
    // The generated Lean writes the λ, which Lean does not introduce.
    expect(leanOf(c), contains('fun ⦃X : C⦄'));
  });

  group("a λ's result type", () {
    const vectors = '''
extern Vec(n: ℕ) → Type = Foo.Vec

extern Fill(n: ℕ) → Vec(n) = Foo.fill

extern Three(n: ℕ) → ℕ = Foo.three unfolds to 3

extern OfHom({X: Type}, {Y: Type}, h: (x: X) → Y) → ℕ = Foo.ofHom
''';

    test('is reduced until it does not mention the variable', () {
      final c = compileOne(
        '$vectors\ntheorem t: OfHom(λ n: ℕ ↦ Fill(Three(n))) = 0\n',
      );
      expectClean(c);
      final statement = (declNamed(c, 'M', 't') as IrTheorem).statement;
      final (_, args) = appSpine((statement as IrBinary).left);
      expect(
        args[1],
        IrApp(
          const IrConst(ConstRef('M', 'Vec')),
          IrNatLit(BigInt.from(3), Prelude.nat.term),
        ),
      );
    });

    test('that still mentions it is an error, not an escaped variable', () {
      final c = compileOne(
        '$vectors\ntheorem t: OfHom(λ n: ℕ ↦ Fill(n)) = 0\n',
      );
      expect(errorCodes(c), ['PL3001']);
    });
  });

  group('the generated Lean states every argument', () {
    test('where a structure is written out', () {
      final c = compileOne('''
$categories
theorem t($cd, F: Functor(C, D), G: Functor(C, D), α: NatTrans(F, G), n: (∀ ⦃X: C⦄: ∀ ⦃Y: C⦄: ∀ f: Hom(X, Y): Comp(Map(F, f), App(α, Y)) = Comp(App(α, X), Map(G, f)))): NatTransMk((λ X: C ↦ App(α, X)), n) = α
''');
      expectClean(c);
      expect(leanOf(c), contains('@CategoryTheory.NatTrans.mk C _ D _ F G'));
      expect(leanOf(c), contains('@CategoryTheory.NatTrans.app C _ D _ F G α'));
    });

    test('where a component of a composition is taken', () {
      final c = compileOne('''
$categories
theorem t($cd, p: C × D, q: C × D, r: C × D, f: Hom(p, q), g: Hom(q, r)): Comp(f, g).1 = Comp(f.1, g.1)
''');
      expectClean(c);
      expect(
        leanOf(c),
        contains('(@CategoryTheory.CategoryStruct.comp (C × D)'),
      );
    });

    test('in a definition that is a construction (0.147.0)', () {
      // `F` only a composition's type mentions, which Lean does not solve.
      final c = compileOne('''
$categories
extern Whisker({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), {F: Functor(C, D)}, {G: Functor(D, C)}, α: NatTrans(Composed(F, G), Composed(F, G))) → Functor(C, D) = CategoryTheory.Foo.whisker from Mathlib.CategoryTheory.Foo

definition W({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), {F: Functor(C, D)}, {G: Functor(D, C)}, α: NatTrans(Composed(F, G), Composed(F, G))) → Functor(C, D): Whisker{F := F, G := G}(α)
''');
      expectClean(c);
      final definition = leanOf(c).split('def W').last;
      expect(definition, contains('@CategoryTheory.Foo.whisker C _ D _ F G α'));
    });

    test("in one by the module's own construction (0.147.0)", () {
      // `isoFunctorOfIsoInverse i := isoInverseOfIsoFunctor i`: `V`'s functors
      // are found in no argument of it.
      final c = compileOne('''
$categories
definition V({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), {F: Functor(C, D)}, {G: Functor(D, C)}, α: NatTrans(Composed(F, G), Composed(F, G))) → Functor(C, D): F

definition W({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), {F: Functor(C, D)}, {G: Functor(D, C)}, α: NatTrans(Composed(F, G), Composed(F, G))) → Functor(C, D): V{F := F, G := G}(α)
''');
      expectClean(c);
      final definition = leanOf(c).split('def W').last;
      expect(definition, contains('@M.V C _ D _ F G α'));
    });

    test("in the check of a proof Lean abstracted (0.147.0)", () {
      final c = compileOne('''
$categories
extern Proof2($cd, F: Functor(C, D), G: Functor(C, D), α: NatTrans(F, G), X: C) → (App(α, X) = App(α, X)) = CategoryTheory.Foo.bar._proof_2
''');
      expectClean(c);
      expect(leanOf(c), contains('@CategoryTheory.NatTrans.app C _ D _ F G α'));
    });

    test('where what is composed is taken as a structure (0.160.0)', () {
      // As Mathlib's `@[simps]` states `(α ≫ β).app X` of the category of
      // functors itself: an `α` that is no arrow yet does not tell Lean which
      // category it is one of.
      String composed(String arrow) {
        final c = compileOne('''
$categories
theorem t($cd, F: Functor(C, D), G: Functor(C, D), H: Functor(C, D), α: $arrow(F, G), β: $arrow(G, H), X: C): App(Comp{obj := Functor(C, D), X := F, Y := G, Z := H}(α, β), X) = App(Comp{obj := Functor(C, D), X := F, Y := G, Z := H}(α, β), X)
''');
        expectClean(c);
        return leanOf(c).split('theorem t').last;
      }

      const stated =
          '@CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor C D)';
      expect(composed('NatTrans'), contains(stated));
      expect(composed('Hom'), isNot(contains(stated)));
    });

    test('and nowhere else', () {
      final c = compileOne('''
$categories
theorem t($cd, F: Functor(C, D), G: Functor(C, D), α: NatTrans(F, G), X: C): App(α, X) = App(α, X)
''');
      expectClean(c);
      final theorem = leanOf(c).split('theorem t').last;
      expect(theorem, isNot(contains('@CategoryTheory')));
    });
  });
}
