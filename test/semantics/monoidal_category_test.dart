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

  // The modules over a ring (since 0.152.0).
  const modules =
      '''
${monoidal}extern class Ring(R: Type(u)) → Type(u) = CommRing from Mathlib.Algebra.Ring.Defs

extern class Group(M: Type(v)) → Type(v) = AddCommGroup from Mathlib.Algebra.Group.Defs

extern class Module(R: Type(u), M: Type(v), a: Ring(R)) → Type(max(u, v)) = Module from Mathlib.Algebra.Module.Defs

extern Modules.{v, u}(R: Type(u), a: Ring(R)) → Type(max(u, v + 1)) = ModuleCat from Mathlib.Algebra.Category.ModuleCat.Basic

extern Made({R: Type(u)}, a: Ring(R), X: Type(v), a': Group(X), a'': Module(R, X)) → Modules.{v, u}(R) = ModuleCat._mkInternal from Mathlib.Algebra.Category.ModuleCat.Basic

extern Carrier.{v, u}({R: Type(u)}, a: Ring(R), self: Modules.{v, u}(R)) → Type(v) = ModuleCat.carrier from Mathlib.Algebra.Category.ModuleCat.Basic projects field 1 of Made

extern Of(R: Type(u), a: Ring(R), X: Type(v), a': Group(X), a'': Module(R, X)) → Modules.{v, u}(R) = ModuleCat.of from Mathlib.Algebra.Category.ModuleCat.Basic unfolds to Made{a}(X){a', a''}

extern moduleCategory(R: Type(u), a: Ring(R)) → Category.{u, u + 1}(Modules.{u, u}(R)) = ModuleCat.moduleCategory from Mathlib.Algebra.Category.ModuleCat.Basic

extern moduleProducts(R: Type(u), a: Ring(R)) → Monoidal(Modules.{u, u}(R)) = ModuleCat.monoidalCategory from Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

extern TensorProduct(R: Type(u), a: Ring(R), M: Type(v), N: Type(w), g: Group(M), h: Group(N), m: Module(R, M), n: Module(R, N)) → Type(max(v, w)) = TensorProduct from Mathlib.LinearAlgebra.TensorProduct.Defs

''';

  group('the modules over a ring', () {
    /// `k(x) = 0` for `x` of the type [given] and `k` of the type [expected].
    Compilation meet(String given, String expected, [String more = '']) =>
        compileOne(
          '${modules}theorem t(R: Type(u), a: Ring(R), M: Modules.{u, u}(R), '
          'N: Modules.{u, u}(R)$more, x: $given, k: (y: $expected) → ℕ): '
          'k(x) = 0\n',
        );

    test('X ⊗ Y is their tensor product, and 𝟙_ the ring', () {
      expectClean(
        meet(
          'Carrier(Tensor(M, N))',
          'TensorProduct(R, Carrier(M), Carrier(N))',
        ),
      );
      expectClean(meet('Carrier(Unit(Modules.{u, u}(R)))', 'R'));
      expect(
        errorCodes(
          meet(
            'Carrier(Tensor(M, N))',
            'TensorProduct(R, Carrier(N), Carrier(M))',
          ),
        ),
        contains('PL3001'),
      );
    });

    test('a module made of a type is that type', () {
      const more = ', X: Type(u), g: Group(X), m: Module(R, X)';
      expectClean(meet('Carrier(Of(R, X))', 'X', more));
    });

    test("one made of another's elements has those, and is not that one", () {
      // `(restrictScalars f).obj L`, of the elements of `L`.
      const more =
          ', S: Type(u), b: Ring(S), L: Modules.{u, u}(S), '
          'g: Group(Carrier(L)), m: Module(R, Carrier(L)), '
          'h: Group(Carrier(M)), n: Module(R, Carrier(M)), '
          'P: (K: Modules.{u, u}(R)) → Type';
      expectClean(meet('Carrier(Of(R, Carrier(L)))', 'Carrier(L)', more));
      // With other operations, `M`'s elements are another module.
      expect(
        errorCodes(meet('P(Of(R, Carrier(M)){h, n})', 'P(M)', more)),
        contains('PL3001'),
      );
    });
  });

  group('the representations of a group (0.153.0)', () {
    const representations =
        '''
${modules}extern Rho(k: Type(u), G: Type(u), V: Type(v), a: Ring(k), g: Group(V), m: Module(k, V)) → Type(max(u, v)) = Representation from Mathlib.RepresentationTheory.Basic

extern Reps.{w, u, v}(k: Type(u), G: Type(v), a: Ring(k), b: Group(G)) → Type(max(max(u, v), w + 1)) = Rep from Mathlib.RepresentationTheory.Rep.Basic

extern RepMade({k: Type(u)}, {G: Type(u)}, a: Ring(k), b: Group(G), V: Type(w), g: Group(V), m: Module(k, V), ρ: Rho(k, G, V)) → Reps.{w, u, u}(k, G) = Rep._mkInternal from Mathlib.RepresentationTheory.Rep.Basic

extern RepV.{w, u, v}({k: Type(u)}, {G: Type(v)}, a: Ring(k), b: Group(G), self: Reps.{w, u, v}(k, G)) → Type(w) = Rep.V from Mathlib.RepresentationTheory.Rep.Basic projects field 1 of RepMade

extern RepRho({k: Type(u)}, {G: Type(u)}, a: Ring(k), b: Group(G), self: Reps.{w, u, u}(k, G)) → Rho(k, G, RepV(self)) = Rep.ρ from Mathlib.RepresentationTheory.Rep.Basic projects field 4 of RepMade

extern RepOf({k: Type(u)}, {G: Type(u)}, a: Ring(k), b: Group(G), {X: Type(w)}, g: Group(X), m: Module(k, X), ρ: Rho(k, G, X)) → Reps.{w, u, u}(k, G) = Rep.of from Mathlib.RepresentationTheory.Rep.Basic unfolds to RepMade{a, b}(X){g, m}(ρ)

extern Trivial(k: Type(u), G: Type(u), V: Type(v), a: Ring(k), b: Group(G), g: Group(V), m: Module(k, V)) → Rho(k, G, V) = Representation.trivial from Mathlib.RepresentationTheory.Basic

extern Tprod({k: Type(u)}, {G: Type(u)}, {V: Type(v)}, {W: Type(w)}, a: Ring(k), b: Group(G), g: Group(V), m: Module(k, V), h: Group(W), n: Module(k, W), ρ: Rho(k, G, V), σ: Rho(k, G, W)) → Rho(k, G, TensorProduct(k, V, W)) = Representation.tprod from Mathlib.RepresentationTheory.Basic

''';

    /// `f(x) = 0` for `x` of the type [given] and `f` of the type [expected].
    Compilation meet(String given, String expected, [String more = '']) =>
        compileOne(
          '${representations}theorem t(k: Type(u), G: Type(u), a: Ring(k), '
          'b: Group(G), A: Reps.{u, u, u}(k, G), '
          'B: Reps.{u, u, u}(k, G)$more, x: $given, '
          'f: (y: $expected) → ℕ): f(x) = 0\n',
        );

    test('one made of an action has its type and its action', () {
      const more =
          ', X: Type(u), g: Group(X), m: Module(k, X), ρ: Rho(k, G, X), '
          'P: (C: Reps.{u, u, u}(k, G)) → Type';
      expectClean(meet('RepV(RepOf(ρ))', 'X', more));
      expectClean(meet('P(RepOf(RepRho(A)))', 'P(A)', more));
      expect(
        errorCodes(meet('P(RepOf(RepRho(A)))', 'P(B)', more)),
        contains('PL3001'),
      );
    });

    test('one forgotten to its module has its type', () {
      // `forget₂`, its concrete categories' own data left out: numbers in the
      // places of the arguments that are not read.
      String forgetful(String target) =>
          '''
${representations}extern Functors(C: Type(u), D: Type(v)) → Type(max(u, v)) = CategoryTheory.Functor from Mathlib.CategoryTheory.Functor.Basic

extern Obj({C: Type(u)}, a: Category.{w, u}(C), {D: Type(v)}, b: Category.{w, v}(D), F: Functors(C, D), X: C) → D = CategoryTheory.Functor.obj from Mathlib.CategoryTheory.Functor.Basic

extern class HasForget(C: Type(u), D: Type(v)) → Type(max(u, v)) = CategoryTheory.HasForget₂ from Mathlib.CategoryTheory.ConcreteCategory.Forget

extern Forget(C: Type(u), n₁ ∈ ℕ, n₂ ∈ ℕ, n₃ ∈ ℕ, n₄ ∈ ℕ, n₅ ∈ ℕ, D: Type(v), h: HasForget(C, D)) → Functors(C, D) = CategoryTheory.forget₂ from Mathlib.CategoryTheory.ConcreteCategory.Forget

theorem t(k: Type(u), G: Type(u), a: Ring(k), b: Group(G), A: Reps.{u, u, u}(k, G), B: Reps.{u, u, u}(k, G), x: Carrier(Obj(Forget(Reps.{u, u, u}(k, G), 0, 0, 0, 0, 0, Modules.{u, u}(k)), A)), f: (y: RepV($target)) → ℕ): f(x) = 0
''';
      expectClean(compileOne(forgetful('A')));
      expect(errorCodes(compileOne(forgetful('B'))), contains('PL3001'));
    });

    test('X ⊗ Y is on the tensor product, and 𝟙_ on the ring', () {
      expectClean(
        meet('RepV(Tensor(A, B))', 'TensorProduct(k, RepV(A), RepV(B))'),
      );
      expectClean(meet('RepV(Unit(Reps.{u, u, u}(k, G)))', 'k'));
      expect(
        errorCodes(
          meet('RepV(Tensor(A, B))', 'TensorProduct(k, RepV(B), RepV(A))'),
        ),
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
