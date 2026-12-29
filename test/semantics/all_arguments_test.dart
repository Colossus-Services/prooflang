// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// `@h` and `@h(a, b)` (since 0.152.0): a variable or hypothesis with none of
/// its arguments filled in, or with each given by position, implicit and
/// instance ones too. Lean itself checks the forms on
/// `RingTheory.LocalProperties.Basic` and the like
/// (`import_roundtrip_*_test.dart`).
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

  const holds = '''
extern Holds(P: {n: ℕ} → (m: ℕ) → Prop) → Prop = Foo.Holds from Foo

''';

  group('@h', () {
    test('is the function itself, its implicit parameter kept', () {
      const theorem = 'theorem t(P: {n: ℕ} → (m: ℕ) → Prop): Holds(@P)\n';
      final text = lean('$holds$theorem');
      expect(text, contains('Foo.Holds @P'));
      // As its η-expansion is, which it is in Lean.
      expect(
        hashOf('$holds$theorem', 't'),
        hashOf(
          '${holds}theorem t(P: {n: ℕ} → (m: ℕ) → Prop): '
              'Holds((λ {n: ℕ} ↦ λ m: ℕ ↦ @P(n, m)))\n',
          't',
        ),
      );
    });

    test('is no constant', () {
      final c = compileOne(
        'extern F({n: ℕ}, m: ℕ) → ℕ = Foo.F from Foo\n\n'
        'theorem t(k: ℕ): @F(k, k) = k\n',
      );
      expect(errorCodes(c), contains('PL2017'));
    });
  });

  group('@h(a, b)', () {
    test('gives implicit arguments by position', () {
      const source =
          'theorem t(P: {n: ℕ} → {m: ℕ} → Prop, h: @P(1, 2)): @P(1, 2)\n';
      expect(lean(source), contains('@P 1 2'));
    });

    test('may stop before the last', () {
      const source =
          'extern All(Q: {m: ℕ} → Prop) → Prop = Foo.All from Foo\n\n'
          'theorem t(P: {n: ℕ} → {m: ℕ} → Prop): All(@P(1))\n';
      // `(@P 1)` would be read as `fun {m} => @P 1`.
      expect(lean(source), contains('Foo.All @(@P 1)'));
    });

    test('takes the arguments of a function its type unfolds to', () {
      const source =
          'extern Property(α: Type) → Type = Foo.Property from Foo '
          'unfolds to ({a: α} → Prop)\n\n'
          'theorem t(P: Property(ℕ)): @P(3) → @P(3)\n';
      expectClean(compileOne(source));
    });

    test('leaves an instance to search with `_`', () {
      const source =
          'extern class C(α: Type) → Type = Foo.C from Foo\n\n'
          'theorem t(α: Type, c: C(α), Q: [x: C(α)] → {n: ℕ} → Prop): '
          '@Q(_, 1) → @Q(_, 1)\n';
      expect(lean(source), contains('@Q _ 1'));
    });

    test('with more than the function takes is an error', () {
      final c = compileOne('theorem t(P: {n: ℕ} → Prop): @P(1, 2) → @P(1)\n');
      expect(errorCodes(c), contains('PL3003'));
    });
  });
}
