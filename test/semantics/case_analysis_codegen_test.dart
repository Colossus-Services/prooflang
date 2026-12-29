// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// The Lean written for definitions by cases and for the instances next to
/// them, each a form Lean rejected while 0.150.0 was made. Lean itself checks
/// them on `CategoryTheory.Limits.Shapes.Multiequalizer`,
/// `CategoryTheory.Limits.Shapes.Products`, `CategoryTheory.Limits.HasLimits`
/// and `CategoryTheory.Preadditive.Biproducts` (the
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

  /// Theorem `t` in the Lean generated for [source].
  String statement(String source) {
    final text = lean(source);
    return text.substring(text.indexOf('theorem t'));
  }

  group('a definition by cases', () {
    const shape = '''
extern Shape → Type = Foo.Shape from Foo

extern First → Shape = Foo.Shape.first from Foo

extern Second → Shape = Foo.Shape.second from Foo

extern Arrow({A: Type}, a: A) → ℕ = Foo.arrow from Foo

extern Cases(motive: (x: Shape) → Type, s: Shape, h_1: motive(First), h_2: motive(Second)) → motive(s) = Foo.f.match_1 from Foo
''';
    const smart = 'set_option smartUnfolding false';

    test('is compared with what it stands for', () {
      expect(lean('$shape\ntheorem t(s: Shape): s = s\n'), contains(smart));
      expect(lean('theorem t(n: ℕ): n = n\n'), isNot(contains(smart)));
    });

    test('states the implicit arguments of its cases', () {
      // Lean has only the motive at a pattern to tell `A` from.
      final text = statement('''
$shape
theorem t(s: Shape, A: Type, a: A): Cases((λ x: Shape ↦ ℕ), s, Arrow(a), Arrow(a)) = Arrow(a)
''');
      expect(text, contains('(@Foo.arrow A a) (@Foo.arrow A a)'));
      expect(text, contains('= Foo.arrow a'));
    });
  });

  test('an extern with an instance at a definition of the module is checked '
      'at every argument', () {
    // `[IsIso (Sigma.desc (inj c))]`: Lean's search does not unfold `inj`.
    String check(String at) => lean('''
extern class Ready(n: ℕ) → Type = Foo.Ready from Foo

definition own(n: ℕ) → ℕ: n

extern Size(n: ℕ, r: Ready($at)) → ℕ = Foo.size from Foo

theorem t(n: ℕ): n = n
''');
    expect(check('own(n)'), contains('  @Foo.size n r\n'));
    expect(check('n'), contains('  Foo.size n\n'));
  });

  group('a family an instance is of', () {
    const sums = '''
extern class HasSum({J: Type}, f: (j: J) → ℕ) → Prop = Foo.HasSum from Foo

extern Sum({J: Type}, f: (j: J) → ℕ, h: HasSum(f)) → ℕ = Foo.sum from Foo

extern Desc({J: Type}, {f: (j: J) → ℕ}, h: HasSum(f), p: (j: J) → f(j) = f(j)) → ℕ = Foo.desc from Foo
''';

    test('is written out where it is a composition', () {
      // Lean solves it as `fun j => g (k j)`, which has no instance.
      final text = statement('''
$sums
theorem t(J: Type, k: (j: J) → ℕ, g: (n: ℕ) → ℕ, h: HasSum(g ∘ k), p: (j: J) → (g ∘ k)(j) = (g ∘ k)(j)): Desc{f := g ∘ k}(p) = 0
''');
      expect(text, contains('@Foo.desc J (g ∘ k) _ '));
    });

    test('is left to Lean where it is a variable', () {
      final text = statement('''
$sums
theorem t(J: Type, k: (j: J) → ℕ, h: HasSum(k), p: (j: J) → k(j) = k(j)): Desc{f := k}(p) = 0
''');
      expect(text, contains('Foo.desc '));
      expect(text, isNot(contains('@Foo.desc')));
    });
  });
}
