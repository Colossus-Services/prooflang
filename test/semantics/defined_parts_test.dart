// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// Parts of what Mathlib defines by them (since 0.158.0): open sets, their
/// preimages and the sections of a presheaf pushed forward; quotients written
/// two ways; homology data carried along a functor; and the instances of a
/// tangent space. Lean itself checks these forms on `AlgebraicGeometry.Scheme`,
/// `GroupTheory.Coset.Basic`, `ShortComplex.PreservesHomology` and
/// `MFDeriv.SpecificFunctions` (`import_roundtrip_*_test.dart`).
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
extern class Quiver.{v, u}(V: Type(u)) → Sort(max(u + 1, v + 2)) = Quiver from Mathlib.Combinatorics.Quiver.Basic

extern Hom({V: Type(u)}, self: Quiver.{v, u}(V), a: V, a': V) → Type(v) = Quiver.Hom from Mathlib.Combinatorics.Quiver.Basic

extern class Category.{v, u}(obj: Type(u)) → Type(max(u, v + 1)) = CategoryTheory.Category from Mathlib.CategoryTheory.Category.Basic

extern class Struct.{v, u}(obj: Type(u)) → Type(max(u, v + 1)) = CategoryTheory.CategoryStruct from Mathlib.CategoryTheory.Category.Basic

extern Comp({obj: Type(u)}, self: Struct.{v, u}(obj), {X: obj}, {Y: obj}, {Z: obj}, a: Hom(X, Y), a': Hom(Y, Z)) → Hom(X, Z) = CategoryTheory.CategoryStruct.comp from Mathlib.CategoryTheory.Category.Basic

extern Functor(C: Type(u₁), a: Category.{v₁, u₁}(C), D: Type(u₂), a': Category.{v₂, u₂}(D)) → Type(max(v₁, max(v₂, max(u₁, u₂)))) = CategoryTheory.Functor from Mathlib.CategoryTheory.Functor.Basic

extern Obj({C: Type(u₁)}, a: Category.{v₁, u₁}(C), {D: Type(u₂)}, a': Category.{v₂, u₂}(D), self: Functor(C, D), a'': C) → D = CategoryTheory.Functor.obj from Mathlib.CategoryTheory.Functor.Basic

''';

  group('an open set', () {
    const opens =
        '''
${categories}extern Space → Type(1) = TopCat from Mathlib.Topology.Category.TopCat.Basic

extern class Topology(X: Type) → Type = TopologicalSpace from Mathlib.Topology.Defs.Basic

extern Points(X: Space) → Type = TopCat.carrier from Mathlib.Topology.Category.TopCat.Basic

extern IsOpen({X: Type}, a: Topology(X), s: Set(X)) → Prop = IsOpen from Mathlib.Topology.Defs.Basic

extern Opens(X: Type, a: Topology(X)) → Type = TopologicalSpace.Opens from Mathlib.Topology.Sets.Opens

extern Open({X: Type}, a: Topology(X), carrier: Set(X), h: IsOpen(carrier)) → Opens(X) = TopologicalSpace.Opens.mk from Mathlib.Topology.Sets.Opens

extern Carrier({X: Type}, a: Topology(X), self: Opens(X)) → Set(X) = TopologicalSpace.Opens.carrier from Mathlib.Topology.Sets.Opens

extern class SetLike(A: Type, B: outParam(Type)) → Type = SetLike from Mathlib.Basic.SetLike.Basic

extern Coe({A: Type}, {B: outParam(Type)}, self: SetLike(A, B), a: A) → Set(B) = SetLike.coe from Mathlib.Basic.SetLike.Basic

extern Preimage({X: Space}, {Y: Space}, f: Hom(X, Y)) → Functor(Opens(Points(Y)), Opens(Points(X))) = TopologicalSpace.Opens.map from Mathlib.Topology.Category.TopCat.Opens

''';
    const space = 'X: Type, a: Topology(X), s: Set(X), h: IsOpen(s), x: X';

    test(
      "is the set it is made of, and its carrier the set it is taken for",
      () {
        const params = '$space, r: Set(X), U: Opens(X), P: Set(X) → Type';
        expectMeets(opens, params, 'P(Coe(Open(s, h)))', 'P(s)');
        expectMeets(opens, params, 'P(Carrier(U))', 'P(Coe(U))');
        expectMeets(opens, params, 'P(Coe(Open(s, h)))', 'P(r)', meets: false);
      },
    );

    test('that is the whole space has every point (0.162.0)', () {
      const whole =
          '${opens}extern class HasTop(α: Type) → Type = Top from '
          'Mathlib.Order.Notation\n\n'
          'extern Whole({α: Type}, self: HasTop(α)) → α = Top.top from '
          'Mathlib.Order.Notation\n\n';
      const params = '$space, t: HasTop(Set(X)), P: Prop → Type';
      const all = 'P(x ∈ Whole{α := Opens(X)})';
      expectMeets(whole, params, all, 'P(true)');
      expectMeets(whole, params, all, 'P(false)', meets: false);
      expectMeets(whole, params, 'P(x ∈ Open(s, h))', 'P(true)', meets: false);
      // Not where another `⊤` of the open sets may be meant.
      expectMeets(
        whole,
        '$space, o: HasTop(Opens(X)), P: Prop → Type',
        all,
        'P(true)',
        meets: false,
      );
    });

    test('has the preimage under a composition of a preimage', () {
      const params =
          'X: Space, Y: Space, Z: Space, f: Hom(X, Y), g: Hom(Y, Z), '
          'U: Opens(Points(Z)), V: Opens(Points(Z)), '
          'P: Opens(Points(X)) → Type';
      const whole = 'P(Obj(Preimage(Comp(f, g)), U))';
      expectMeets(
        opens,
        params,
        whole,
        'P(Obj(Preimage(f), Obj(Preimage(g), U)))',
      );
      expectMeets(
        opens,
        params,
        whole,
        'P(Obj(Preimage(f), Obj(Preimage(g), V)))',
        meets: false,
      );
    });
  });

  group('a quotient', () {
    const quotients = '''
extern class HasQuotient(A: outParam(Type(u)), B: Type(v)) → Type(max(u + 1, v)) = HasQuotient from Mathlib.Algebra.Quotient

extern Quot(A: outParam(Type(u)), {B: Type(v)}, self: HasQuotient(A, B), b: B) → Type(max(u, v)) = HasQuotient.Quotient from Mathlib.Algebra.Quotient

extern Relation(α: Type(u)) → Type(u) = Setoid from Init.Core

extern Classes({α: Type(u)}, s: Relation(α)) → Type(u) = Quotient from Init.Core

extern Subgroup(G: Type(u), a: Group(G)) → Type(u) = Subgroup from Mathlib.Algebra.Group.Subgroup.Defs

extern LeftRel({α: Type(u)}, a: Group(α), s: Subgroup(α)) → Relation(α) = QuotientGroup.leftRel from Mathlib.GroupTheory.Coset.Defs

extern Ideal(R: Type(u), a: Ring(R)) → Type(u) = Ideal from Mathlib.RingTheory.Ideal.Defs

extern First({R: Type(u)}, a: Ring(R)) → HasQuotient(R, Ideal(R)) = Ideal.instHasQuotient from Mathlib.RingTheory.Ideal.Quotient.Defs

extern Second({R: Type(u)}, a: Ring(R)) → HasQuotient(R, Ideal(R)) = Ideal.instHasQuotient_1 from Mathlib.RingTheory.Ideal.Quotient.Defs

''';

    test('by a subgroup is that by the relation of its cosets', () {
      const params = 'G: Type(u), a: Group(G), s: Subgroup(G), r: Subgroup(G)';
      expectMeets(quotients, params, 'Quot(G, s)', 'Classes(LeftRel(s))');
      expectMeets(
        quotients,
        params,
        'Quot(G, s)',
        'Classes(LeftRel(r))',
        meets: false,
      );
    });

    test('by an ideal is one at either instance, and not at another', () {
      const params =
          'R: Type(u), a: Ring(R), I: Ideal(R), J: Ideal(R), '
          'o: HasQuotient(R, Ideal(R))';
      expectMeets(quotients, params, 'Quot(R){First}(I)', 'Quot(R){Second}(I)');
      expectMeets(
        quotients,
        params,
        'Quot(R){First}(I)',
        'Quot(R){Second}(J)',
        meets: false,
      );
      expectMeets(
        quotients,
        params,
        'Quot(R){First}(I)',
        'Quot(R){o}(I)',
        meets: false,
      );
    });
  });

  test('homology data carried along a functor has its parts carried', () {
    const homology =
        '''
${categories}extern class HasZero(C: Type(u), a: Category.{v, u}(C)) → Type(max(u, v)) = CategoryTheory.Limits.HasZeroMorphisms from Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

extern Complex(C: Type(u), a: Category.{v, u}(C), a': HasZero(C)) → Type(max(u, v)) = CategoryTheory.ShortComplex from Mathlib.Algebra.Homology.ShortComplex.Basic

extern Image({C: Type(u)}, {D: Type(u)}, a: Category.{v, u}(C), a': Category.{v, u}(D), z: HasZero(C), w: HasZero(D), S: Complex(C), F: Functor(C, D)) → Complex(D) = CategoryTheory.ShortComplex.map from Mathlib.Algebra.Homology.ShortComplex.Basic

extern Data({C: Type(u)}, a: Category.{v, u}(C), a': HasZero(C), S: Complex(C)) → Type(max(u, v)) = CategoryTheory.ShortComplex.LeftHomologyData from Mathlib.Algebra.Homology.ShortComplex.LeftHomology

extern Kernel({C: Type(u)}, a: Category.{v, u}(C), a': HasZero(C), {S: Complex(C)}, self: Data(S)) → C = CategoryTheory.ShortComplex.LeftHomologyData.K from Mathlib.Algebra.Homology.ShortComplex.LeftHomology

extern class Preserves({C: Type(u)}, {D: Type(u)}, a: Category.{v, u}(C), a': Category.{v, u}(D), F: Functor(C, D)) → Prop = Foo.Preserves from Foo.Bar

extern class Keeps({C: Type(u)}, {D: Type(u)}, a: Category.{v, u}(C), a': Category.{v, u}(D), F: Functor(C, D)) → Prop = Foo.Keeps from Foo.Bar

extern Carried({C: Type(u)}, {D: Type(u)}, a: Category.{v, u}(C), a': Category.{v, u}(D), z: HasZero(C), w: HasZero(D), {S: Complex(C)}, h: Data(S), F: Functor(C, D), p: Preserves(F), q: Keeps(F)) → Data(Image(S, F)) = CategoryTheory.ShortComplex.LeftHomologyData.map from Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

''';
    const params =
        'C: Type(u), D: Type(u), a: Category.{v, u}(C), b: Category.{v, u}(D), '
        'z: HasZero(C), w: HasZero(D), S: Complex(C), h: Data(S), j: Data(S), '
        'F: Functor(C, D), P: D → Type';
    expectMeets(
      homology,
      params,
      'P(Kernel(Carried(h, F)))',
      'P(Obj(F, Kernel(h)))',
    );
    expectMeets(
      homology,
      params,
      'P(Kernel(Carried(h, F)))',
      'P(Obj(F, Kernel(j)))',
      meets: false,
    );
  });
}
