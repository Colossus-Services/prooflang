// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// Terms an import has in Lean's own form, against the same written plainly
/// (since 0.157.0): `n + 1`, `1` and `<` at ℕ, a map coerced at the instance its
/// type declares, a pair whose type hides that it is one, and a word of a
/// language. Lean itself checks these on `Mathlib.Computability.Language` and
/// the like (`import_roundtrip_*_test.dart`).
void main() {
  group('at ℕ', () {
    const numbers = '''
extern class HAddOf(α: Type, β: Type, γ: outParam(Type)) → Type = HAdd from Init.Prelude

extern Sum({α: Type}, {β: Type}, {γ: outParam(Type)}, self: HAddOf(α, β, γ), a: α, b: β) → γ = HAdd.hAdd from Init.Prelude

extern class OneOf(α: Type) → Type = One from Init.Prelude

extern class OfNumeral(α: Type, n: ℕ) → Type = OfNat from Init.Prelude

extern Numeral({α: Type}, n: ℕ, self: OfNumeral(α, n)) → α = OfNat.ofNat from Init.Prelude

extern OneNumeral({α: Type}, a: OneOf(α)) → OfNumeral(α, 1) = One.toOfNat1 from Init.Data.Zero

''';

    /// `x : X(given)` where `X(other)` is taken: clean only where these are one.
    String at(String given, String other, {String params = ''}) =>
        '${numbers}theorem t(X: ℕ → Type, n: ℕ, $params'
        'x: X($given), k: (y: X($other)) → ℕ): k(x) = 0\n';

    test('a sum is one', () {
      expectClean(compileOne(at('Sum(n, (1: ℕ))', 'n + 1')));
      expectClean(
        compileOne(at('Sum(n, Numeral{α := ℕ}(1){OneNumeral})', 'n + 1')),
      );
      expect(
        errorCodes(compileOne(at('Sum(n, (1: ℕ))', 'n + 2'))),
        contains('PL3001'),
      );
    });

    test('a sum at a local instance may be another', () {
      expect(
        errorCodes(
          compileOne(
            at('Sum{s}(n, (1: ℕ))', 'n + 1', params: 's: HAddOf(ℕ, ℕ, ℕ), '),
          ),
        ),
        contains('PL3001'),
      );
    });
  });

  group('a map coerced at the instance its type declares', () {
    const maps = '''
extern class FunLike(F: Type(u), α: outParam(Type(v)), β: outParam((x: α) → Type(w))) → Type(max(u, max(v, w))) = DFunLike from Mathlib.Basic.FunLike.Basic

extern Coe({F: Type(u)}, {α: outParam(Type(v))}, {β: outParam((x: α) → Type(w))}, self: FunLike(F, α, β), a: F, a': α) → β(a') = DFunLike.coe from Mathlib.Basic.FunLike.Basic

extern class MulOneClass(M: Type(u)) → Type(u) = MulOneClass from Mathlib.Algebra.Group.Defs

extern MonoidHom(M: Type(u), N: Type(v), a: MulOneClass(M), a': MulOneClass(N)) → Type(max(u, v)) = MonoidHom from Mathlib.Algebra.Group.Hom.Defs

extern MulEquiv(M: Type(u), N: Type(v), a: MulOneClass(M), a': MulOneClass(N)) → Type(max(u, v)) = MulEquiv from Mathlib.Algebra.Group.Equiv.Defs

extern ToMonoidHom({M: Type(u)}, {N: Type(v)}, a: MulOneClass(M), a': MulOneClass(N), h: MulEquiv(M, N)) → MonoidHom(M, N) = MulEquiv.toMonoidHom from Mathlib.Algebra.Group.Equiv.Defs

extern HomFunLike({M: Type(u)}, {N: Type(v)}, a: MulOneClass(M), a': MulOneClass(N)) → FunLike(MonoidHom(M, N), M, (λ x: M ↦ N)) = MonoidHom.instFunLike from Mathlib.Algebra.Group.Hom.Defs

''';
    String values(String params, String given) =>
        '${maps}theorem t(M: Type(u), N: Type(v), a: MulOneClass(M), '
        "b: MulOneClass(N), e: MulEquiv(M, N), x: M, $params P: N → Type, "
        'p: P($given), k: (q: P(Coe(e, x))) → ℕ): k(p) = 0\n';

    test('is the map it comes from', () {
      expectClean(compileOne(values('', 'Coe(ToMonoidHom(e), x)')));
      expectClean(
        compileOne(values('', 'Coe{self := HomFunLike}(ToMonoidHom(e), x)')),
      );
    });

    test('may be another, at a local instance', () {
      expect(
        errorCodes(
          compileOne(
            values(
              's: FunLike(MonoidHom(M, N), M, (λ x: M ↦ N)),',
              'Coe{self := s}(ToMonoidHom(e), x)',
            ),
          ),
        ),
        contains('PL3001'),
      );
    });
  });

  test('.1 and .2 are of what is a pair once unfolded', () {
    const pairs =
        'extern Couple(α: Type) → Type = Foo.Couple from Foo.Bar '
        'unfolds to α × ℕ\n'
        'extern Lone(α: Type) → Type = Foo.Lone from Foo.Bar\n';
    expectClean(
      compileOne(
        '${pairs}theorem t(α: Type, p: Couple(α), P: α → ℕ → Prop, '
        'h: P(p.1, p.2)): P(p.1, p.2)\n',
      ),
    );
    expect(
      errorCodes(
        compileOne(
          '${pairs}theorem t(α: Type, p: Lone(α), P: α → Prop, h: P(p.1)): '
          'P(p.1)\n',
        ),
      ),
      isNotEmpty,
    );
  });

  test('a language has words, the lists of its letters', () {
    const languages = '''
extern Language(α: Type(u)) → Type(u) = Language from Mathlib.Computability.Language unfolds to Set(List(α))

''';
    String member(String type) =>
        '${languages}theorem t(α: Type(u), l: Language(α), x: $type, '
        'h: x ∈ l): x ∈ l\n';
    expectClean(compileOne(member('List(α)')));
    expect(errorCodes(compileOne(member('α'))), isNotEmpty);
  });
}
