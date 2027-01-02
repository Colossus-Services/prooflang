// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// The Lean written for forms Lean rejected before 0.155.0, for want of a type,
/// an instance or an argument it does not find, and two proofs the checker did
/// not take for equal. Lean itself checks them on
/// `Combinatorics.Additive.AP.Three.Behrend`, `Algebra.GradedMonoid`,
/// `CategoryTheory.Limits.VanKampen`, `Analysis.InnerProductSpace.l2Space`,
/// `CategoryTheory.Category.ReflQuiv` and
/// `CategoryTheory.Functor.KanExtension.Basic` (the
/// `import_roundtrip_*_test.dart` pins).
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

  group('a cast of a power', () {
    test('of a difference states the exponent', () {
      final text = lean(
        'theorem t(n ∈ ℕ, d ∈ ℕ): '
        '((n * (d - 1) ^ 2: ℕ): ℝ) = ((n * (d - 1) ^ 2: ℕ): ℝ)\n',
      );
      expect(text, contains('^ (2 : ℕ)'));
    });

    test('of a variable is as before', () {
      final text = lean(
        'theorem t(n ∈ ℕ, d ∈ ℕ): '
        '((n * d ^ 2: ℕ): ℝ) = ((n * d ^ 2: ℕ): ℝ)\n',
      );
      expect(text, contains('d ^ 2'));
      expect(text, isNot(contains('(2 : ℕ)')));
    });
  });

  group('an operand of what a type synonym unfolds to', () {
    // `GradedMonoid A` is `Sigma A`, and has the product.
    const graded = '''
extern Pairs(A: ℕ → Type) → Type = Foo.Pairs from Foo

extern Graded(A: ℕ → Type) → Type = Foo.Graded from Foo unfolds to Pairs(A)

extern PairsMk({A: ℕ → Type}, i ∈ ℕ, a: A(i)) → Pairs(A) = Foo.Pairs.mk from Foo

extern class Mul(α: Type) → Type = Mul from Init.Prelude
''';

    test('is shown at the synonym', () {
      final text = lean('''
$graded
theorem t(A: ℕ → Type, m: Mul(Graded(A)), i ∈ ℕ, a: A(i), b: Graded(A)): PairsMk(i, a) * b = b
''');
      expect(
        text,
        contains(
          '(show Foo.Graded A from (Foo.Pairs.mk i a : Foo.Pairs A)) * b',
        ),
      );
    });

    test('is left alone where both are of one type', () {
      final text = lean('''
$graded
theorem t(A: ℕ → Type, m: Mul(Graded(A)), a: Graded(A), b: Graded(A)): a * b = b
''');
      expect(text, contains('a * b'));
      expect(text, isNot(contains('show')));
    });
  });

  test('a class nothing written tells is searched for', () {
    // `GMonoid.gnpow` at the family `fun _ => R`: its `{_ : AddMonoid ι}` is
    // mentioned by its instance alone.
    final text = lean('''
extern class Index(ι: Type) → Type = Foo.Index from Foo

extern class Powers({ι: Type}, A: ι → Type, x: Index(ι)) → Type = Foo.Powers from Foo

extern Power({ι: Type}, {A: ι → Type}, {x: Index(ι)}, self: Powers{ι := ι}(A), n ∈ ℕ, {i: ι}, a: A(i)) → A(i) = Foo.Powers.power from Foo

theorem t(ι: Type, R: Type, x: Index(ι), p: Powers((λ i: ι ↦ R)), n ∈ ℕ, k: ι, a: R): (Power{ι := ι, A := (λ i: ι ↦ R)}(n){i := k}(a): R) = a
''');
    expect(text, contains('@Foo.Powers.power ι (fun (i : ι) => R) '));
    expect(text, contains('inferInstance _ n'));
  });

  group('in category theory', () {
    const categories = '''
extern class Category(obj: Type(u)) → Type(u) = CategoryTheory.Category from Mathlib.CategoryTheory.Category.Basic

extern Hom({C: Type(u)}, a: Category(C), X: C, Y: C) → Type = CategoryTheory.Hom from Mathlib.CategoryTheory.Category.Basic

extern Functor(C: Type(u), a: Category(C), D: Type(u), b: Category(D)) → Type(u) = CategoryTheory.Functor from Mathlib.CategoryTheory.Functor.Basic

extern Composed({C: Type(u)}, a: Category(C), {D: Type(u)}, b: Category(D), {E: Type(u)}, c: Category(E), F: Functor(C, D), G: Functor(D, E)) → Functor(C, E) = CategoryTheory.Functor.comp from Mathlib.CategoryTheory.Functor.Basic

extern NatTrans({C: Type(u)}, a: Category(C), {D: Type(u)}, b: Category(D), F: Functor(C, D), G: Functor(C, D)) → Type(u) = CategoryTheory.NatTrans from Mathlib.CategoryTheory.NatTrans
''';

    test('an arrow by cases states the ends', () {
      // `IsPullback (if h : j = i then eqToHom … else …) …`.
      final text = lean('''
$categories
extern dite({α: Sort(u)}, c: Prop, h: Decidable(c), t: (x: c) → α, e: (x: ¬c) → α) → α = dite from Init.Prelude

extern Square({C: Type(u)}, a: Category(C), {X: C}, {Y: C}, f: Hom(X, Y)) → Prop = CategoryTheory.Square from Mathlib.CategoryTheory.Square

theorem t(C: Type(u), a: Category(C), X: C, Y: C, i ∈ ℕ, j ∈ ℕ, f: Hom(X, Y), g: Hom(X, Y)): Square(dite(i = j, (λ h: i = j ↦ f), (λ h: ¬(i = j) ↦ g))) → Square(f)
''');
      expect(text, contains('@CategoryTheory.Square C _ X Y (dite'));
      expect(text, contains('CategoryTheory.Square f'));
    });

    test('an unfolding states a functor only a composition mentions', () {
      // `StructuredArrow.map₂` is `Comma.map {F₁ := 𝟭 _} …`.
      final text = lean('''
$categories
extern Whisker({C: Type(u)}, a: Category(C), {D: Type(u)}, b: Category(D), {F: Functor(C, D)}, {G: Functor(D, C)}, α: NatTrans(Composed(F, G), Composed(F, G))) → Functor(C, D) = CategoryTheory.whisker from Mathlib.CategoryTheory.Whisker

extern Whiskered({C: Type(u)}, a: Category(C), {D: Type(u)}, b: Category(D), {F: Functor(C, D)}, {G: Functor(D, C)}, α: NatTrans(Composed(F, G), Composed(F, G))) → Functor(C, D) = CategoryTheory.whiskered from Mathlib.CategoryTheory.Whisker unfolds to Whisker{F := F, G := G}(α)

theorem t: 0 = 0
''');
      expect(text, contains('(@CategoryTheory.whisker C _ D _ F G α)'));
    });

    test('a definition on a quotient lets search unfold', () {
      final text = lean('''
$categories
extern Quotient({C: Type(u)}, a: Category(C)) → Type(u) = CategoryTheory.Quotient from Mathlib.CategoryTheory.Quotient

definition Free(C: Type(u), a: Category(C)) → Type(u): Quotient{C := C}

definition Plain(C: Type(u), a: Category(C)) → Type(u): C
''');
      const option = 'set_option backward.isDefEq.respectTransparency false in';
      expect(text, contains('$option\ndef Free'));
      expect(text, isNot(contains('$option\ndef Plain')));
    });
  });

  test('a composition of injective maps is read on its own (0.159.0)', () {
    // `Affine.Simplex.map_comp`: Lean does not solve `Injective (?g ∘ ?f)`
    // against `Injective ⇑(g.comp f)`. Another proof is written as before.
    final text = lean('''
extern Injective({α: Type}, {β: Type}, f: α → β) → Prop = Function.Injective from Init.Data.Function

extern Composed({α: Type}, {β: Type}, {γ: Type}, {g: β → γ}, {f: α → β}, hg: Injective(g), hf: Injective(f)) → Injective(λ x: α ↦ g(f(x))) = Function.Injective.comp from Init.Data.Function

extern Again({α: Type}, {β: Type}, {f: α → β}, hf: Injective(f)) → Injective(f) = Foo.again from Foo

theorem composed(A: Type, B: Type, C: Type, g: B → C, f: A → B, hg: Injective(g), hf: Injective(f), P: (p: Injective(λ x: A ↦ g(f(x)))) → Prop): P(Composed(hg, hf)) → P(Composed(hg, hf))

theorem again(A: Type, B: Type, f: A → B, hf: Injective(f), P: (p: Injective(f)) → Prop): P(Again(hf)) → P(Again(hf))
''');
    // With every argument, as a λ does not tell `g` and `f`.
    expect(text, contains('(@Function.Injective.comp A B C g f hg hf :)'));
    expect(text, contains('Foo.again hf'));
    expect(text, isNot(contains('Foo.again hf :)')));
  });

  test('a map that only a proof is about is stated (0.159.0)', () {
    // `Submonoid.LocalizationMap.map_id`: `hy : ∀ y : S, g y ∈ T` at `g := id`
    // is `∀ y : S, y ∈ S`, which does not tell Lean `g`.
    String lifting(String map) => lean('''
extern Maps(A: Type, B: Type) → Type = MonoidHom from Foo

extern Same(A: Type) → Maps(A, A) = MonoidHom.id from Foo

extern Other(A: Type) → Maps(A, A) = Foo.other from Foo

extern Fits({A: Type}, {B: Type}, g: Maps(A, B)) → Prop = Foo.Fits from Foo

extern Lift({A: Type}, {B: Type}, {g: Maps(A, B)}, hy: Fits(g)) → ℕ = Foo.lift from Foo

theorem t(A: Type, h: Fits($map(A))): Lift(h) = Lift(h)
''');
    expect(lifting('Same'), contains('@Foo.lift A A (MonoidHom.id A) h'));
    expect(lifting('Other'), contains('Foo.lift h'));
    expect(lifting('Other'), isNot(contains('@Foo.lift')));
  });

  test('the image by a coimage is stated as Mathlib does (0.159.0)', () {
    // `CategoryTheory.Abelian.OfCoimageImageComparisonIsIso.imageFactorisation`
    // is compiled so; the option is set for no other abelian category's.
    String stated(String name) => lean(
      'extern Image(n: ℕ) → ℕ = CategoryTheory.Abelian.$name from Foo\n'
      'theorem t: 0 = 0\n',
    );
    const option = 'set_option backward.isDefEq.respectTransparency false in';
    expect(
      stated('OfCoimageImageComparisonIsIso.imageFactorisation'),
      contains(option),
    );
    expect(stated('image'), isNot(contains(option)));
  });

  group('any two proofs of a proposition are equal', () {
    const points = '''
extern Point → Type = Foo.Point from Foo

extern PointMk(x ∈ ℕ, y ∈ ℕ, positive: x > 0) → Point = Foo.Point.mk from Foo

extern PointX(self: Point) → ℕ = Foo.Point.x from Foo projects field 1 of PointMk

extern PointY(self: Point) → ℕ = Foo.Point.y from Foo projects field 2 of PointMk

extern Positive(self: Point) → (PointX(self) > 0) = Foo.positive from Foo
''';

    test('one of them a hypothesis', () {
      expectClean(
        compileOne('''
$points
theorem t(p: Point, w: PointX(p) > 0, P: (n: ℕ) → (h: n > 0) → Type, x: P(PointX(p), Positive(p)), Q: (y: P(PointX(p), w)) → Prop): Q(x)
'''),
      );
    });

    test('so a structure rebuilt from its fields is itself', () {
      // `(op S).unop`, for a short complex `S`.
      const statement =
          'theorem t(p: Point, q: Point, P: Point → Type, '
          'x: P(PointMk(PointX(p), PointY(p), Positive(p))), '
          'Q: (y: P(#)) → Prop): Q(x)\n';
      expectClean(compileOne('$points\n${statement.replaceAll('#', 'p')}'));
      final other = compileOne('$points\n${statement.replaceAll('#', 'q')}');
      expect(other.diagnostics.where((d) => d.isError), isNotEmpty);
    });

    test('but fields of two structures are none', () {
      final c = compileOne('''
$points
theorem t(p: Point, q: Point, P: Point → Type, x: P(PointMk(PointX(p), PointY(q), Positive(p))), Q: (y: P(p)) → Prop): Q(x)
''');
      expect(c.diagnostics.where((d) => d.isError), isNotEmpty);
    });
  });
}
