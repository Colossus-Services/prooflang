// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Mathlib's concrete categories (since 0.148.0): an arrow of `GrpCat` is a
/// `GrpCat.Hom`, a group rebuilt from its carrier is the group, and the Lean
/// written for them is one Lean accepts. Lean itself checks these forms on
/// `Mathlib.Algebra.Category.Grp.Basic` and the like
/// (`import_roundtrip_concrete_test.dart`).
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

  // Groups and their homomorphisms, as a category's objects and arrows. The
  // constructors' Lean names are those Mathlib gives.
  String groups({String constructor = 'GrpCat.mk'}) =>
      '''
extern class Quiver.{v, u}(V: Type(u)) → Sort(max(u + 1, v + 2)) = Quiver from Mathlib.Combinatorics.Quiver.Basic

extern Arrow({V: Type(u)}, self: Quiver.{v, u}(V), a: V, a': V) → Type(v) = Quiver.Hom from Mathlib.Combinatorics.Quiver.Basic

extern class Category.{v, u}(obj: Type(u)) → Type(max(u, v + 1)) = CategoryTheory.Category from Mathlib.CategoryTheory.Category.Basic

extern class Grp(G: Type(u)) → Type(u) = Group from Mathlib.Algebra.Group.Defs

extern GrpCat.{u} → Type(u + 1) = GrpCat from Mathlib.Algebra.Category.Grp.Basic

extern GrpCatMk(carrier: Type(u), str: Grp(carrier)) → GrpCat.{u} = $constructor from Mathlib.Algebra.Category.Grp.Basic

extern Carrier(self: GrpCat.{u}) → Type(u) = GrpCat.carrier from Mathlib.Algebra.Category.Grp.Basic projects field 1 of GrpCatMk

extern Str(self: GrpCat.{u}) → Grp(Carrier(self)) = GrpCat.str from Mathlib.Algebra.Category.Grp.Basic projects field 2 of GrpCatMk

extern GrpHom(A: GrpCat.{u}, B: GrpCat.{u}) → Type(u) = GrpCat.Hom from Mathlib.Algebra.Category.Grp.Basic

extern grpCategory → Category.{u, u + 1}(GrpCat.{u}) = GrpCat.instCategory from Mathlib.Algebra.Category.Grp.Basic
''';

  group('an arrow', () {
    String given(String local) =>
        '${groups()}\n'
        'theorem t(X: GrpCat.{u}, Y: GrpCat.{u}$local, f: Arrow(X, Y), '
        'k: (g: GrpHom(X, Y)) → ℕ): k(f) = 0\n';

    test('is the homomorphism its category is named after', () {
      expectClean(compileOne(given('')));
    });

    test('is not, under a local category', () {
      expect(
        errorCodes(compileOne(given(', b: Category.{u, u + 1}(GrpCat.{u})'))),
        contains('PL3001'),
      );
    });

    test('the other way round is not', () {
      expect(
        errorCodes(
          compileOne(
            '${groups()}\n'
            'theorem t(X: GrpCat.{u}, Y: GrpCat.{u}, f: Arrow(X, Y), '
            'k: (g: GrpHom(Y, X)) → ℕ): k(f) = 0\n',
          ),
        ),
        contains('PL3001'),
      );
    });
  });

  group("a category's zero arrow with its instance stated", () {
    // `ShortComplex.mk`'s `f ≫ g = 0`, given `HomologicalComplex.d_comp_d`.
    const zeros = '''
extern class Zeros(C: Type(u), a: Category.{v, u}(C)) → Sort(max(u + 1, v + 1)) = CategoryTheory.Limits.HasZeroMorphisms from Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

extern class ZeroOf(α: Type(u)) → Type(u) = Zero from Mathlib.Algebra.Notation.Defs

extern class OfNumeral(α: Type(u), n: ℕ) → Type(u) = OfNat from Init.Prelude

extern Numeral({α: Type(u)}, n: ℕ, self: OfNumeral(α, n)) → α = OfNat.ofNat from Init.Prelude

extern ZeroNumeral({α: Type(u)}, a: ZeroOf(α)) → OfNumeral(α, 0) = Zero.toOfNat0 from Mathlib.Algebra.Notation.Defs

extern ZeroArrow({C: Type(u)}, {a: Category.{v, u}(C)}, self: Zeros(C), X: C, Y: C) → ZeroOf(Arrow(X, Y)) = CategoryTheory.Limits.HasZeroMorphisms.zero from Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
''';
    String given(String instance) =>
        '${groups()}\n$zeros\n'
        'theorem t(C: Type(u), a: Category.{v, u}(C), z: Zeros(C), X: C, '
        'Y: C, w: ZeroOf(Arrow(X, Y)), f: Arrow(X, Y), '
        'P: (h: f = Numeral(0){ZeroNumeral{$instance}}) → ℕ, h: f = 0): '
        'P(h) = 0\n';

    test('is the numeral', () {
      expectClean(compileOne(given('ZeroArrow{C := C}(X, Y)')));
    });

    test('is not, at another zero', () {
      expect(errorCodes(compileOne(given('w'))), contains('PL3001'));
    });
  });

  group('an object rebuilt from its carrier', () {
    // `GrpCat.of ↑X`, its instance left to search.
    String given(String constructor, String object) =>
        '${groups(constructor: constructor)}\n'
        'theorem t(X: GrpCat.{u}, Y: GrpCat.{u}, P: (Z: GrpCat.{u}) → Type, '
        'h: P(GrpCatMk(Carrier(X))), k: (p: P($object)) → ℕ): k(h) = 0\n';

    test('is the object, whatever Mathlib names the constructor', () {
      for (final constructor in [
        'GrpCat.mk',
        'GrpCat.of',
        'GrpCat._mkInternal',
      ]) {
        expectClean(compileOne(given(constructor, 'X')));
      }
    });

    test('is no other', () {
      expect(
        errorCodes(compileOne(given('GrpCat.of', 'Y'))),
        contains('PL3001'),
      );
    });
  });

  group("'_' in an unfolding", () {
    const laws = '''
extern Checked → Type = Foo.Checked from Foo

extern CheckedMk(n: ℕ, positive: n > 0) → Checked = Foo.Checked.mk from Foo
''';

    test('is a proof, which Lean finds', () {
      final text = lean(
        '$laws\nextern Three → Checked = Foo.three from Foo '
        'unfolds to CheckedMk(3, _)\n',
      );
      expect(text, contains('  (rfl : (Foo.three : Foo.Checked) ='));
      expect(text, contains('Foo.Checked.mk 3 _'));
    });

    test('is no data', () {
      // A hole there would make the unfolding say nothing.
      final c = compileOne(
        '$laws\nextern Three(h: ∀ n: ℕ: n > 0) → Checked = Foo.three from Foo '
        'unfolds to CheckedMk(_, h(3))\n',
      );
      expect(errorCodes(c), contains('PL3009'));
    });

    test('is nothing anywhere else', () {
      for (final elsewhere in [
        'theorem t: CheckedMk(3, _) = CheckedMk(3, _)\n',
        'definition three() → Checked: CheckedMk(3, _)\n',
        'extern Law → (CheckedMk(3, _) = CheckedMk(3, _)) = Foo.law from Foo\n',
      ]) {
        expect(
          compileOne('$laws\n$elsewhere').hasErrors,
          isTrue,
          reason: elsewhere,
        );
      }
    });

    test('and one without it is checked as before', () {
      final text = lean('extern Three → ℕ = Foo.three from Foo unfolds to 3\n');
      expect(text, contains(' :=\n  rfl\n'));
      expect(text, isNot(contains('(rfl : ')));
    });
  });

  group('the generated Lean', () {
    test("allows a constructor Mathlib's linter keeps for itself", () {
      const option = 'set_option linter.internalConstructors false';
      const use = '\ntheorem t(X: GrpCat.{u}): X = X\n';
      expect(
        lean('${groups(constructor: 'GrpCat._mkInternal')}$use'),
        contains(option),
      );
      expect(lean('${groups()}$use'), isNot(contains(option)));
    });

    test(
      'checks an unfolding about category theory as Mathlib compiles it',
      () {
        // `ModuleCat.ExtendScalars.obj'`, whose instance Lean finds only so.
        const option =
            'set_option backward.isDefEq.respectTransparency false in';
        final text = lean(
          '${groups()}\n'
          'extern Arrows(X: GrpCat.{u}, a: Category.{u, u + 1}(GrpCat.{u})) → '
          'Type(max(u + 1, u + 1)) = Foo.arrows from Foo '
          'unfolds to Category.{u, u + 1}(GrpCat.{u})\n'
          'extern Three → ℕ = Foo.three from Foo unfolds to 3\n',
        );
        expect(option.allMatches(text), hasLength(1));
        expect(
          text.indexOf(option),
          inInclusiveRange(
            text.indexOf('-- extern Arrows'),
            text.indexOf('-- extern Three'),
          ),
        );
      },
    );

    test('states no universe of the constant it applies', () {
      // `Subfunctor {C} (F : Cᵒᵖ ⥤ Type w)` at an `X : SSet.{u}`: `w` is
      // `Subfunctor`'s own.
      final text = lean('''
extern Family(C: Type(v), D: Type(w)) → Type(max(v, w)) = Foo.Family from Foo

extern Sets.{u} → Type(u + 1) = Foo.Sets from Foo unfolds to Family(ℕ, Type(u))

extern Any({C: Type(v)}, F: Family(C, Type(w))) → Type = Foo.Any from Foo

theorem t(X: Sets.{u}): Any(X) = Any(X)
''');
      expect(text, contains('(Type _) from X)'));
      expect(text, isNot(contains('Type w) from')));
    });

    test('states the arguments of a map whose class settles the others', () {
      // `ConcreteCategory.hom {C} {_ : Category C} {FC} {CC} …
      // [ConcreteCategory C FC]`: Lean solved `C` as `Group ↑X` from `FC` at
      // `X` and `X`.
      const concrete =
          'extern class Concrete(C: Type(u), a: Category.{v, u}(C), '
          'FC: outParam(C → C → Type(w)), CC: outParam(C → Type(w))) → '
          'Type(max(u, w)) = Foo.Concrete from Foo\n'
          'extern Hom({C: Type(u)}, {a: Category.{v, u}(C)}, '
          '{FC: outParam(C → C → Type(w))}, {CC: outParam(C → Type(w))}, '
          'self: Concrete(C, FC, CC), {X: C}, {Y: C}, f: Arrow(X, Y)) → '
          'FC(X, Y) = Foo.hom from Foo\n';
      final text = lean(
        '${groups()}\n$concrete\n'
        'theorem t(X: GrpCat.{u}, f: Arrow(X, X)): '
        'Hom{C := GrpCat.{u}, FC := (λ A: GrpCat.{u} ↦ λ B: GrpCat.{u} ↦ '
        'GrpHom(A, B)), X := X, Y := X}(f) = '
        'Hom{C := GrpCat.{u}, FC := (λ A: GrpCat.{u} ↦ λ B: GrpCat.{u} ↦ '
        'GrpHom(A, B)), X := X, Y := X}(f)\n',
      );
      expect(text, contains('@Foo.hom GrpCat.{u} _ (fun (A : GrpCat.{u})'));
    });
  });
}
