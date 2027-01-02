// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// What Mathlib defines by `rfl` of maps and of sums (since 0.159.0): the
/// coercion of a composition of maps composes theirs, that of an identity does
/// nothing; `Sum.elim f g` at a side is `f` or `g`; every arrow has the property
/// `⊤`; and a subobject's order is the inclusion of its sets. Lean itself checks
/// these forms on `AffineSpace.Simplex.Basic`, `Sites.Hypercover.Zero` and
/// `MorphismProperty.Comma` (`import_roundtrip_*_test.dart`).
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

  group('the coercion of maps', () {
    const maps = '''
extern class Coercion(F: Type, α: outParam(Type), β: outParam(α → Type)) → Type = DFunLike

extern Apply({F: Type}, {α: outParam(Type)}, {β: outParam(α → Type)}, self: Coercion(F, α, β), f: F, a: α) → β(a) = DFunLike.coe

extern Maps(A: Type, B: Type) → Type = MonoidHom

extern Composed({A: Type}, {B: Type}, {C: Type}, g: Maps(B, C), f: Maps(A, B)) → Maps(A, C) = MonoidHom.comp

extern Same(A: Type) → Maps(A, A) = MonoidHom.id

extern Other({A: Type}, {B: Type}, {C: Type}, g: Maps(B, C), f: Maps(A, B)) → Maps(A, C) = Foo.other

extern Coerced(A: Type, B: Type) → Coercion(Maps(A, B), A, λ x: A ↦ B) = MonoidHom.instFunLike

''';
    const params =
        'A: Type, B: Type, C: Type, g: Maps(B, C), f: Maps(A, B), x: A, '
        'P: C → Type, Q: A → Type';
    // [map], from [source] to [target], applied to [a].
    String at(String map, String source, String target, String a) =>
        'Apply{Coerced($source, $target)}($map, $a)';
    final applied = 'P(${at('g', 'B', 'C', at('f', 'A', 'B', 'x'))})';

    test('of a composition composes theirs', () {
      String composed(String name) => 'P(${at('$name(g, f)', 'A', 'C', 'x')})';
      expectMeets(maps, params, composed('Composed'), applied);
      expectMeets(maps, params, composed('Other'), applied, meets: false);
    });

    test('of an identity does nothing', () {
      expectMeets(maps, params, 'Q(${at('Same(A)', 'A', 'A', 'x')})', 'Q(x)');
    });

    test('at a local instance may be another', () {
      expectMeets(
        maps,
        '$params, i: Coercion(Maps(A, C), A, λ x: A ↦ C)',
        'P(Apply{i}(Composed(g, f), x))',
        applied,
        meets: false,
      );
    });
  });

  test('Sum.elim at a side is the function of that side', () {
    const sums = '''
extern Sums(α: Type, β: Type) → Type = Sum from Init.Core

extern Inl({α: Type}, {β: Type}, a: α) → Sums(α, β) = Sum.inl from Init.Core

extern Inr({α: Type}, {β: Type}, a: β) → Sums(α, β) = Sum.inr from Init.Core

extern Elim({α: Type}, {β: Type}, {γ: Type}, f: α → γ, g: β → γ, x: Sums(α, β)) → γ = Sum.elim from Mathlib.Basic.Sum.Basic

''';
    const params =
        'A: Type, B: Type, C: Type, f: A → C, g: B → C, a: A, b: B, '
        'P: C → Type';
    expectMeets(sums, params, 'P(Elim(f, g, Inl(a)))', 'P(f(a))');
    expectMeets(sums, params, 'P(Elim(f, g, Inr(b)))', 'P(g(b))');
    expectMeets(sums, params, 'P(Elim(f, g, Inl(a)))', 'P(g(b))', meets: false);
  });

  test("a subobject's order is the inclusion of its sets", () {
    const subobjects = '''
extern class SetLike(A: Type, B: outParam(Type)) → Type = SetLike

extern Coe({A: Type}, {B: outParam(Type)}, self: SetLike(A, B), a: A) → Set(B) = SetLike.coe

extern Subgroup(G: Type, a: Group(G)) → Type = Subgroup

extern Loose(G: Type, a: Group(G)) → Type = Foo.Loose

''';
    void expectIncluded(String type, {required bool meets}) => expectMeets(
      subobjects,
      'G: Type, a: Group(G), H: $type(G), K: $type(G)',
      'H ≤ K',
      'Coe(H) ⊆ Coe(K)',
      meets: meets,
    );
    expectIncluded('Subgroup', meets: true);
    expectIncluded('Loose', meets: false);
  });
}
