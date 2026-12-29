// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Mathlib's monoidal and induced categories (since 0.151.0): an arrow of a
/// category induced from another, `X ⊗ Y` where a monoidal structure defines
/// it, and the Lean written for the constants they are stated with. Lean
/// itself checks these forms on `Mathlib.CategoryTheory.Monoidal.End` and the
/// like (`import_roundtrip_monoidal_test.dart`).
void main() {
  /// The Lean generated for loose module `M` of [source].
  String lean(String source) {
    final c = compileOne(source);
    expectClean(c);
    final env = c.environment;
    return LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      unfoldingOf: env.anyUnfolding,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
  }

  const categories = '''
extern class Quiver.{v, u}(V: Type(u)) → Sort(max(u + 1, v + 2)) = Quiver from Mathlib.Combinatorics.Quiver.Basic

extern Hom({V: Type(u)}, self: Quiver.{v, u}(V), a: V, a': V) → Type(v) = Quiver.Hom from Mathlib.Combinatorics.Quiver.Basic

extern class Struct.{v, u}(obj: Type(u)) → Type(max(u, v + 1)) = CategoryTheory.CategoryStruct from Mathlib.CategoryTheory.Category.Basic

extern class Category.{v, u}(obj: Type(u)) → Type(max(u, v + 1)) = CategoryTheory.Category from Mathlib.CategoryTheory.Category.Basic

extern Comp({obj: Type(u)}, self: Struct.{v, u}(obj), {X: obj}, {Y: obj}, {Z: obj}, a: Hom(X, Y), a': Hom(Y, Z)) → Hom(X, Z) = CategoryTheory.CategoryStruct.comp from Mathlib.CategoryTheory.Category.Basic

''';

  group('an arrow of an induced category', () {
    // Groups in a category, whose arrows are those of the monoids they are.
    const induced =
        '''
${categories}extern Induced({C: Type(u₁)}, D: Type(u₂), F: C → D) → Type(u₁) = CategoryTheory.InducedCategory from Mathlib.CategoryTheory.InducedCategory unfolds to C

extern InducedHom({C: Type(u₁)}, {D: Type(u₂)}, a: Category.{v, u₂}(D), {F: C → D}, X: Induced(D, F), Y: Induced(D, F)) → Type(v) = CategoryTheory.InducedCategory.Hom from Mathlib.CategoryTheory.InducedCategory

extern InducedHomHom({C: Type(u₁)}, {D: Type(u₂)}, a: Category.{v, u₂}(D), {F: C → D}, {X: Induced(D, F)}, {Y: Induced(D, F)}, self: InducedHom(X, Y)) → Hom(F(X), F(Y)) = CategoryTheory.InducedCategory.Hom.hom from Mathlib.CategoryTheory.InducedCategory

extern Monoids(C: Type(u), a: Category.{v, u}(C)) → Type(max(u, v)) = CategoryTheory.Mon from Mathlib.CategoryTheory.Monoidal.Mon

extern Groups(C: Type(u), a: Category.{v, u}(C)) → Type(max(u, v)) = CategoryTheory.Grp from Mathlib.CategoryTheory.Monoidal.Grp

extern ToMonoid({C: Type(u)}, a: Category.{v, u}(C), self: Groups(C)) → Monoids(C) = CategoryTheory.Grp.toMon from Mathlib.CategoryTheory.Monoidal.Grp

''';

    test('is one between the objects it is induced by', () {
      expectClean(
        compileOne('''
${induced}theorem t(C: Type(u), a: Category.{v, u}(C), G: Groups(C), H: Groups(C), f: Hom(G, H), k: (g: Hom(ToMonoid(G), ToMonoid(H))) → ℕ): k(InducedHomHom(f)) = 0
'''),
      );
      expectClean(
        compileOne('''
${induced}theorem t(C: Type(u₁), D: Type(u₂), a: Category.{v, u₂}(D), F: C → D, X: Induced(D, F), Y: Induced(D, F), f: Hom(X, Y), k: (g: Hom(F(X), F(Y))) → ℕ): k(InducedHomHom(f)) = 0
'''),
      );
    });

    test('is not, under a local category, nor in another', () {
      expect(
        errorCodes(
          compileOne('''
${induced}theorem t(C: Type(u), a: Category.{v, u}(C), b: Category.{v, max(u, v)}(Groups(C)), G: Groups(C), H: Groups(C), f: Hom(G, H), k: (g: Hom(ToMonoid(G), ToMonoid(H))) → ℕ): k(InducedHomHom(f)) = 0
'''),
        ),
        contains('PL3001'),
      );
      expect(
        errorCodes(
          compileOne('''
${induced}theorem t(C: Type(u), a: Category.{v, u}(C), X: C, Y: C, G: Groups(C), f: Hom(X, Y), k: (g: Hom(ToMonoid(G), ToMonoid(G))) → ℕ): k(InducedHomHom(f)) = 0
'''),
        ),
        contains('PL3001'),
      );
    });
  });

  // Monoidal categories, the opposite of one, and endofunctors.
  const monoidal =
      '''
${categories}extern class MonoidalStruct(C: Type(u), a: Category.{v, u}(C)) → Type(max(u, v)) = CategoryTheory.MonoidalCategoryStruct from Mathlib.CategoryTheory.Monoidal.Category

extern class Monoidal(C: Type(u), a: Category.{v, u}(C)) → Type(max(u, v)) = CategoryTheory.MonoidalCategory from Mathlib.CategoryTheory.Monoidal.Category

extern ToStruct({C: Type(u)}, {a: Category.{v, u}(C)}, self: Monoidal(C)) → MonoidalStruct(C) = CategoryTheory.MonoidalCategory.toMonoidalCategoryStruct from Mathlib.CategoryTheory.Monoidal.Category

extern Tensor({C: Type(u)}, {a: Category.{v, u}(C)}, self: MonoidalStruct(C), X: C, Y: C) → C = CategoryTheory.MonoidalCategoryStruct.tensorObj from Mathlib.CategoryTheory.Monoidal.Category

extern Unit(C: Type(u), {a: Category.{v, u}(C)}, self: MonoidalStruct(C)) → C = CategoryTheory.MonoidalCategoryStruct.tensorUnit from Mathlib.CategoryTheory.Monoidal.Category

extern Mopposite(C: Type(u)) → Type(u) = CategoryTheory.MonoidalOpposite from Mathlib.CategoryTheory.Monoidal.Opposite

extern Mop({C: Type(u)}, unmop: C) → Mopposite(C) = CategoryTheory.MonoidalOpposite.mop from Mathlib.CategoryTheory.Monoidal.Opposite

extern Unmop({C: Type(u)}, self: Mopposite(C)) → C = CategoryTheory.MonoidalOpposite.unmop from Mathlib.CategoryTheory.Monoidal.Opposite projects field 1 of Mop

extern Functor(C: Type(u₁), a: Category.{v₁, u₁}(C), D: Type(u₂), a': Category.{v₂, u₂}(D)) → Type(max(v₁, max(v₂, max(u₁, u₂)))) = CategoryTheory.Functor from Mathlib.CategoryTheory.Functor.Basic

extern Composed({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), {E: Type(u₃)}, a'': Category.{v₃, u₃}(E), F: Functor(C, D), G: Functor(D, E)) → Functor(C, E) = CategoryTheory.Functor.comp from Mathlib.CategoryTheory.Functor.Basic

extern IdFunctor(C: Type(u₁), a: Category.{v₁, u₁}(C)) → Functor(C, C) = CategoryTheory.Functor.id from Mathlib.CategoryTheory.Functor.Basic

extern Endofunctors(C: Type(u), a: Category.{v, u}(C)) → Monoidal(Functor(C, C)) = CategoryTheory.endofunctorMonoidalCategory from Mathlib.CategoryTheory.Monoidal.End

''';

  group('X ⊗ Y', () {
    /// `k(p) = 0` for `p : P(given)` and `k` of `P(expected)`: clean only
    /// where the two are one object of [type].
    Compilation meet(String params, String type, String given, String other) =>
        compileOne(
          '${monoidal}theorem t($params, P: (Z: $type) → Type, p: P($given), '
          'k: (q: P($other)) → ℕ): k(p) = 0\n',
        );
    const c = 'C: Type(u), a: Category.{v, u}(C), m: Monoidal(C)';

    test('of the monoidal opposite is the product the other way', () {
      const params = '$c, X: Mopposite(C), Y: Mopposite(C)';
      expectClean(
        meet(
          params,
          'Mopposite(C)',
          'Tensor(X, Y)',
          'Mop(Tensor(Unmop(Y), Unmop(X)))',
        ),
      );
      expectClean(
        meet(params, 'Mopposite(C)', 'Unit(Mopposite(C))', 'Mop(Unit(C))'),
      );
      expect(
        errorCodes(
          meet(
            params,
            'Mopposite(C)',
            'Tensor(X, Y)',
            'Mop(Tensor(Unmop(X), Unmop(Y)))',
          ),
        ),
        contains('PL3001'),
      );
    });

    test('is not, under a local monoidal structure of it', () {
      expect(
        errorCodes(
          meet(
            '$c, b: Category.{v, u}(Mopposite(C)), n: Monoidal(Mopposite(C)), '
                'X: Mopposite(C), Y: Mopposite(C)',
            'Mopposite(C)',
            'Tensor(X, Y)',
            'Mop(Tensor(Unmop(Y), Unmop(X)))',
          ),
        ),
        contains('PL3001'),
      );
    });

    test('of endofunctors is their composition, where that is stated', () {
      const params =
          'C: Type(u), a: Category.{v, u}(C), F: Functor(C, C), '
          'G: Functor(C, C)';
      const type = 'Functor(C, C)';
      const stated = '{ToStruct{Endofunctors(C)}}';
      expectClean(meet(params, type, 'Tensor$stated(F, G)', 'Composed(F, G)'));
      expect(
        errorCodes(meet(params, type, 'Tensor$stated(F, G)', 'Composed(G, F)')),
        contains('PL3001'),
      );
      // Functors have another monoidal structure, which search finds.
      expect(
        errorCodes(meet(params, type, 'Tensor(F, G)', 'Composed(F, G)')),
        contains('PL3001'),
      );
    });
  });

  group('the generated Lean', () {
    test('states a class an implicit argument is at', () {
      // `F.μ` at `Functor.Monoidal.toLaxMonoidal`, of the endofunctors.
      final text = lean('''
extern class Shape(C: Type) → Type = Foo.Shape from Foo.Bar
extern class Strong(C: Type, {a: Shape(C)}, {b: Shape(C)}) → Type = Foo.Strong from Foo.Bar
extern class Lax(C: Type, {a: Shape(C)}, {b: Shape(C)}) → Type = Foo.Lax from Foo.Bar
extern toLax({C: Type}, {a: Shape(C)}, {b: Shape(C)}, self: Strong(C){a := a, b := b}) → Lax(C){a := a, b := b} = Foo.Strong.toLax from Foo.Bar
extern mu(C: Type, {a: Shape(C)}, {b: Shape(C)}, self: Lax(C){a := a, b := b}, n: ℕ) → ℕ = Foo.mu from Foo.Bar
extern other(C: Type) → Shape(C) = Foo.other from Foo.Bar
theorem t(C: Type, a: Shape(C), s: Strong(C){a := a, b := other(C)}): mu(C){toLax{C := C, b := other(C)}}(0) = 0
''');
      expect(text, contains('@Foo.Strong.toLax C _ (Foo.other C) _'));
    });

    test(
      'states the category of a composition beside a structure of arrows',
      () {
        // `(f ≫ g).toHom = f.toHom ≫ g.toHom`, whose left side is of type
        // `Space.Hom X Z`, no `X ⟶ Z`.
        final text = lean('''
${categories}extern Space → Type(1) = Foo.Space from Foo.Bar
extern SpaceHom(X: Space, Y: Space) → Type = Foo.Space.Hom from Foo.Bar
extern spaceCategory → Category.{0, 1}(Space) = Foo.Space.instCategory from Foo.Bar
extern Ringed → Type(1) = Foo.Ringed from Foo.Bar
extern ToSpace(X: Ringed) → Space = Foo.Ringed.toSpace from Foo.Bar
extern ToHom({X: Ringed}, {Y: Ringed}, f: Hom(X, Y)) → SpaceHom(ToSpace(X), ToSpace(Y)) = Foo.Ringed.Hom.toHom from Foo.Bar
theorem t(X: Ringed, Y: Ringed, Z: Ringed, f: Hom(X, Y), g: Hom(Y, Z)): ToHom(Comp(f, g)) = Comp{obj := Space}(ToHom(f), ToHom(g))
''');
        expect(
          text,
          contains(
            '@CategoryTheory.CategoryStruct.comp Foo.Space _ '
            '(Foo.Ringed.toSpace X)',
          ),
        );
      },
    );

    test("states no universe of another constant's as a type's", () {
      // `DirectLimit F₁ f₁`, whose `T` is told by `f₁` alone.
      final text = lean('''
extern Limit({ι: Type(u_1)}, F: ι → Type(u_4), {T: (i: ι) → Sort(u_8)}, f: (i: ι) → T(i)) → Type(max(u_4, u_1)) = Foo.Limit from Foo.Bar
theorem t(ι: Type(u_1), F: ι → Type(u_2), T: ι → Type(u_3), f: (i: ι) → T(i), z: Limit(F, f)): z = z
''');
      // Not `(Foo.Limit F f : Type (max u_4 u_1))`.
      expect(text, contains('(z : Foo.Limit F f)'));
    });
  });
}
