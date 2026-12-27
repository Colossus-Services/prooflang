// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Finite sets: `Finset(α)`, `range`, `card`, filters `{x ∈ S | P}` over a
/// finite S, and the big operators `∏`/`∑` (ASCII `prod`/`sum`).
void main() {
  test('round-trip through the canonical printer', () {
    for (final src in [
      'theorem t: (∏ i ∈ range(3): i + 1) = 6\n',
      'theorem t(n ∈ ℕ): ∑ i ∈ range(n): i = 0 ∨ n > 0\n',
      'theorem t(n ∈ ℕ): card({r ∈ range(n) | gcd(n, r) = 1}) ≤ n\n',
    ]) {
      final first = parseString(src).module;
      expect(parseString(src).diagnostics, isEmpty, reason: src);
      final printed = const AstPrinter().printModule(first);
      expect(printed, src);
      expect(parseString(printed).module, first);
    }
  });

  test('the ASCII spellings mean the same as ∏ and ∑', () {
    expect(
      hashOf('theorem t: (prod i ∈ range(3): i) = 0', 't'),
      hashOf('theorem t: (∏ i ∈ range(3): i) = 0', 't'),
    );
    expect(
      hashOf('theorem t: (sum i ∈ range(3): i) = 3', 't'),
      hashOf('theorem t: (∑ i ∈ range(3): i) = 3', 't'),
    );
  });

  test('`prod` and `sum` stay usable as names', () {
    final c = compileOne(
      'definition sum(a ∈ ℕ, b ∈ ℕ) → ℕ: a + b\n'
      'theorem t: sum(1, 2) = 3\n',
    );
    expectClean(c);
  });

  test('a filter over a Finset is a Finset', () {
    final c = compileOne(
      'definition R(n ∈ ℕ) → Finset(ℕ): {r ∈ range(n) | gcd(n, r) = 1}\n',
    );
    expectClean(c);
  });

  group('finsetProd(s, f) and finsetSum(s, f) (0.132.0)', () {
    test('take a function that is no λ', () {
      expectClean(
        compileOne(
          'theorem t(s: Finset(ℕ), f: ℕ → ℕ): finsetSum(s, f) = finsetSum(s, f)\n'
          'proof t: by: rfl\n'
          'theorem u(s: Finset(ℕ), f: ℕ → ℤ): '
          'finsetProd(s, f) = finsetProd(s, f)\n'
          'proof u: by: rfl\n',
        ),
      );
    });

    test('at a λ are the notation, with its hash', () {
      for (final (symbol, name) in [('∏', 'finsetProd'), ('∑', 'finsetSum')]) {
        expect(
          hashOf('theorem t: $name(range(3), (λ i: ℕ ↦ i)) = 0\n', 't'),
          hashOf('theorem t: ($symbol i ∈ range(3): i) = 0\n', 't'),
        );
      }
      // The references every such hash holds stay the symbols.
      expect(Prelude.bigProd.ref, const ConstRef.std('∏'));
      expect(Prelude.bigSum.ref, const ConstRef.std('∑'));
    });
  });

  group('finsetFilter(p, s) (0.130.0)', () {
    const builder =
        'theorem t(s: Finset(ℕ)): {x ∈ s | x > 1} = {x ∈ s | x > 1}\n';

    test('takes a predicate that is no λ', () {
      expectClean(
        compileOne(
          'theorem t(α: Type(u), p: α → Prop, s: Finset(α)): '
          'finsetFilter(p, s) ⊆ s\n'
          'proof t: by: exact Finset.filter_subset _ _\n',
        ),
      );
    });

    test('without its predicate is written as a λ in Lean', () {
      // `Finset.filter` takes `[DecidablePred p]` after `p`: alone it is no
      // `(α → Prop) → Finset α → Finset α`.
      final c = compileOne(
        'theorem t(α: Type, g: (α → Prop) → Finset(α) → Finset(α), '
        'h: g = finsetFilter): g = finsetFilter\n'
        'proof t: by: exact h\n',
      );
      expectClean(c);
      final env = c.environment;
      final lean = LeanCodegen(
        typeOf: (r) => env[r]?.type,
        structureOf: env.structure,
        externOf: env.extern,
        planner: ProofPlanner(),
      ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
      expect(lean, contains('g = (fun (p : α → Prop) s => Finset.filter p s)'));
    });

    test('is the builder over a Finset', () {
      expect(
        hashOf(
          'theorem t(s: Finset(ℕ)): finsetFilter((λ x: ℕ ↦ x > 1), s) = '
              'finsetFilter((λ x: ℕ ↦ x > 1), s)\n',
          't',
        ),
        hashOf(builder, 't'),
      );
    });

    test('left the name builders are hashed under as it was', () {
      // Another one would give every theorem with a finite builder a new
      // hash, and Lean its proof to check again.
      expect(Prelude.filter.ref, const ConstRef.std('filter'));
    });

    test('is no name of a user\'s own `filter`', () {
      expectClean(
        compileOne(
          'definition filter(n ∈ ℕ) → ℕ: n\n'
          'theorem t: filter(1) = 1\n'
          'proof t: by: rfl\n',
        ),
      );
    });
  });

  test('a filter over a Set stays a Set', () {
    final c = compileOne(
      'definition S → Set(ℕ): {1}\n'
      'definition T → Set(ℕ): {x ∈ S | x > 0}\n',
    );
    expectClean(c);
  });

  test('∪ keeps the operands\' collection type', () {
    final c = compileOne(
      'definition U(n ∈ ℕ) → Finset(ℕ): range(n) ∪ range(2)\n',
    );
    expectClean(c);
  });

  group('set image {f(x) | x ∈ S}', () {
    test('round-trips, and is not confused with a builder or literal', () {
      for (final src in [
        'definition D(n ∈ ℕ) → Finset(ℕ): {2 * i | i ∈ range(n)}\n',
        'definition B(n ∈ ℕ) → Finset(ℕ): {i ∈ range(n) | i > 1}\n',
        'definition L → Set(ℕ): {1, 2}\n',
        'definition A(n ∈ ℕ) → Finset(ℕ): {|i - n| | i ∈ range(n)}\n',
      ]) {
        final r = parseString(src);
        expect(r.diagnostics, isEmpty, reason: src);
        final printed = const AstPrinter().printModule(r.module);
        expect(printed, src);
        expect(parseString(printed).module, r.module);
      }
      final d =
          parseString('definition D → Finset(ℕ): {2 * i | i ∈ range(3)}\n')
                  .module
                  .declarations
                  .single
              as DefinitionDecl;
      expect(d.body, isA<SetImageExpr>());
    });

    test('over a Finset it is a Finset, over a Set a Set', () {
      expectClean(
        compileOne('definition D(n ∈ ℕ) → Finset(ℕ): {2 * i | i ∈ range(n)}\n'),
      );
      expectClean(
        compileOne(
          'definition S → Set(ℕ): {1}\n'
          'definition T → Set(ℕ): {x + 1 | x ∈ S}\n',
        ),
      );
    });

    test('the value type sets the element type', () {
      expectClean(
        compileOne(
          'definition R(n ∈ ℕ) → Finset(ℤ): {(i : ℤ) - 1 | i ∈ range(n)}\n',
        ),
      );
    });

    test('an image over a type is an error with a hint', () {
      final c = compileOne('definition T → Set(ℕ): {2 * x | x ∈ ℕ}\n');
      expect(errorCodes(c), [TypeCodes.notASet.id]);
    });
  });

  test('a big operator over a Set is an error', () {
    final c = compileOne(
      'definition S → Set(ℕ): {1}\n'
      'theorem t: (∑ x ∈ S: x) = 1\n',
    );
    expect(errorCodes(c), [TypeCodes.notASet.id]);
  });

  group('terms whose type depends on the index (0.145.0)', () {
    // The index escaped into the type of the sum, which stopped the compiler
    // (`EuclideanSpace.ball_zero_eq`, whose `x i` is at `(λ i ↦ ℝ)(i)`).
    const families =
        'extern Const(A: Type, n: ℕ) → Type = Const from Foo unfolds to A\n'
        'extern Fam(n: ℕ) → Type = Fam from Foo\n';

    test('are of the one type it reduces to', () {
      for (final term in ['(∑ i ∈ range(n): f(i)) = 0', '{f(i) | i ∈ s} = s']) {
        expectClean(
          compileOne(
            '${families}theorem t(n: ℕ, s: Set(ℕ), '
            'f: (i: ℕ) → Const(ℕ, i)): $term\n',
          ),
        );
      }
    });

    test('are refused when there is none', () {
      for (final term in ['(∑ i ∈ range(n): f(i)) = 0', '{f(i) | i ∈ s} = s']) {
        final c = compileOne(
          '${families}theorem t(n: ℕ, s: Set(ℕ), f: (i: ℕ) → Fam(i)): $term\n',
        );
        expect(errorCodes(c), contains('PL3001'), reason: term);
      }
    });
  });

  test('the generated Lean uses Finset.prod, filter and card', () {
    final c = compileOne(
      'theorem t(n ∈ ℕ): '
      'card({r ∈ range(n) | gcd(n, r) = 1}) ≤ ∏ i ∈ range(n): i + 1\n',
    );
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(
      lean,
      contains(
        'Finset.card (Finset.filter (fun (r : ℕ) => Nat.gcd n r = 1) '
        '(Finset.range n)) ≤ Finset.prod (Finset.range n) '
        '(fun (i : ℕ) => i + 1)',
      ),
    );
  });
}
