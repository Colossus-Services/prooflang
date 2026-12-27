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
