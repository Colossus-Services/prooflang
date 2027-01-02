// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// A natural number or an integer as an element of any ring, `(n: R)`
/// (since 0.136.0): Lean's `Nat.cast` and `Int.cast`, at an ascription
/// only, where `R` has an instance that gives the cast.
/// `test/lean/import_roundtrip_casts_test.dart` checks with Lean that it
/// means the same.
void main() {
  /// The coercions in the statement of theorem `t` of [source], printed
  /// with their target types.
  List<String> castsOf(String source) {
    final c = compileOne(source);
    expectClean(c);
    final t = declNamed(c, 'M', 't') as IrTheorem;
    const p = IrPrinter();
    final casts = <String>[];
    visitTerm(t.statement, (x, _) {
      if (x is IrCoe) casts.add('${p.term(x.term)}: ${p.term(x.targetType)}');
    });
    return casts;
  }

  /// Checks that [source] is refused with a type mismatch.
  void expectMismatch(String source) =>
      expect(errorCodes(compileOne(source)), [TypeCodes.typeMismatch.id]);

  group('a number ascribed at a ring', () {
    test('is cast to it, from ℕ and from ℤ', () {
      expect(
        castsOf(
          'theorem t(R: Type(u), i: Ring(R), n: ℕ, z: ℤ, x: R): '
          '(n: R) * x = x * (z: R)',
        ),
        ['n: R', 'z: R'],
      );
    });

    test('by any class that gives the cast, outside the prelude too', () {
      expect(
        castsOf('''
extern class AddMonoidWithOne(R: Type(u)) → Type(u) = AddMonoidWithOne

theorem t(R: Type(u), i: AddMonoidWithOne(R), n: ℕ, x: R): (n: R) = x
'''),
        ['n: R'],
      );
    });

    test('however the instance is bound', () {
      expect(
        castsOf(
          'theorem t(R: Type(u)): ∀ {i: Ring(R)}: ∀ n: ℕ: (n: R) = (n: R)',
        ),
        hasLength(2),
      );
    });

    test('a compound number states its own type', () {
      expect(
        castsOf(
          'theorem t(R: Type, i: Ring(R), n: ℕ, x: R): ((n - 1: ℕ): R) = x',
        ),
        ['n - 1: R'],
      );
      expect(castsOf('theorem t(R: Type, i: Ring(R), x: R): ((3: ℕ): R) = x'), [
        '3: R',
      ]);
    });

    test('a numeral alone is the ring\'s own, no cast', () {
      expect(
        castsOf('theorem t(R: Type, i: Ring(R), x: R): (3: R) = x'),
        isEmpty,
      );
    });
  });

  group('no cast', () {
    test('without an instance that gives it', () {
      expectMismatch('theorem t(R: Type, n: ℕ, x: R): (n: R) = x');
      expectMismatch(
        'theorem t(R: Type, i: AddCommGroup(R), n: ℕ, x: R): (n: R) = x',
      );
      // Another type's instance.
      expectMismatch(
        'theorem t(R: Type, S: Type, i: Ring(S), n: ℕ, x: R): (n: R) = x',
      );
      expectMismatch('theorem t(n: ℕ, s: Set(ℕ)): (n: Set(ℕ)) = s');
    });

    test('from ℤ by a class that casts ℕ only', () {
      expectMismatch('''
extern class AddMonoidWithOne(R: Type(u)) → Type(u) = AddMonoidWithOne

theorem t(R: Type(u), i: AddMonoidWithOne(R), z: ℤ, x: R): (z: R) = x
''');
    });

    test('from ℚ and ℝ', () {
      expectMismatch('theorem t(R: Type, i: Field(R), q: ℚ, x: R): (q: R) = x');
      expectMismatch('theorem t(R: Type, i: Field(R), q: ℝ, x: R): (q: R) = x');
    });

    test('unless it is written', () {
      // Lean inserts it here; ProofLang asks which is meant.
      expectMismatch('theorem t(R: Type, i: Ring(R), n: ℕ, x: R): x = n');
      expectMismatch('theorem t(R: Type, i: Ring(R), n: ℕ, x: R): x * n = x');
    });

    test('of a sum or a difference, which Lean casts at its leaves', () {
      // `(n - 1 : R)` is `↑n - 1` in Lean, not `↑(n - 1)`: refused, with
      // both spelled out by the hint.
      final c = compileOne(
        'theorem t(R: Type, i: Ring(R), n: ℕ, x: R): (n - 1: R) = x',
      );
      expect(errorCodes(c), [TypeCodes.typeMismatch.id]);
      expect(
        c.diagnostics.expand((d) => d.hints).join('\n'),
        contains('((n - 1: ℕ): R)'),
      );
    });
  });

  group('at the types Lean gives a cast', () {
    test('extended naturals and the like, by name', () {
      expect(
        castsOf('''
extern ENat → Type = ENat

theorem t(n: ℕ, x: ENat): (n: ENat) = x
'''),
        ['n: ENat'],
      );
      // No `Int.cast` there.
      expectMismatch('''
extern ENat → Type = ENat

theorem t(z: ℤ, x: ENat): (z: ENat) = x
''');
    });

    test('a type with a bottom or a top added, from ℕ only (0.138.0)', () {
      for (final type in ['WithBot', 'WithTop']) {
        final extern = 'extern $type(α: Type) → Type = $type\n\n';
        expect(
          castsOf('${extern}theorem t(n: ℕ, x: $type(ℕ)): (n: $type(ℕ)) = x'),
          ['n: $type(ℕ)'],
        );
        // Lean has no `IntCast (WithBot ℤ)`.
        expectMismatch(
          '${extern}theorem t(z: ℤ, x: $type(ℤ)): (z: $type(ℤ)) = x',
        );
        expectMismatch(
          '${extern}theorem t(A: Type, n: ℕ, x: $type(A)): (n: $type(A)) = x',
        );
      }
    });

    test('binary numbers and the integers of a number field (0.162.0)', () {
      const types =
          'extern Num → Type = Num\n'
          'extern ZNum → Type = ZNum\n'
          'extern Integers(K: Type, i: Field(K)) → Type = '
          'NumberField.RingOfIntegers\n\n';
      for (final type in ['Num', 'ZNum', 'Integers(K)']) {
        expect(
          castsOf(
            '${types}theorem t(K: Type, i: Field(K), n: ℕ, x: $type): '
            '(n: $type) = x',
          ),
          hasLength(1),
        );
      }
      for (final type in ['ZNum', 'Integers(K)']) {
        expect(
          castsOf(
            '${types}theorem t(K: Type, i: Field(K), z: ℤ, x: $type): '
            '(z: $type) = x',
          ),
          hasLength(1),
        );
      }
      // A `Num` is no negative number.
      expectMismatch('${types}theorem t(z: ℤ, x: Num): (z: Num) = x');
    });

    test('quaternions, over a ring only (0.162.0)', () {
      const quaternion =
          'extern class Semiring(R: Type) → Type = Semiring\n'
          'extern Quaternion(R: Type) → Type = Quaternion\n\n';
      for (final number in ['ℕ', 'ℤ']) {
        String cast(String classOf) =>
            '${quaternion}theorem t(R: Type, i: $classOf(R), n: $number, '
            'q: Quaternion(R)): (n: Quaternion(R)) = q';
        expect(castsOf(cast('CommRing')), hasLength(1));
        expectMismatch(cast('Semiring'));
      }
      // Of numbers, where those have a negation.
      expect(
        castsOf(
          '${quaternion}theorem t(n: ℕ, q: Quaternion(ℝ)): '
          '(n: Quaternion(ℝ)) = q',
        ),
        hasLength(1),
      );
      expectMismatch(
        '${quaternion}theorem t(n: ℕ, q: Quaternion(ℕ)): '
        '(n: Quaternion(ℕ)) = q',
      );
    });

    test('a monoid algebra, by its exponents too (0.162.0)', () {
      const algebra =
          'extern class Semiring(R: Type) → Type = Semiring\n'
          'extern class Zero(M: Type) → Type = Zero\n'
          'extern A(R: Type, M: Type, i: Semiring(R)) → Type = '
          'AddMonoidAlgebra\n'
          'extern MvPolynomial(σ: Type, R: Type, i: Semiring(R)) → Type = '
          'MvPolynomial\n\n';
      String cast(String exponents, String type) =>
          '${algebra}theorem t(R: Type, M: Type, i: Semiring(R), '
          '${exponents}n: ℕ, a: $type): (n: $type) = a';
      expect(castsOf(cast('m: AddMonoid(M), ', 'A(R, M)')), hasLength(1));
      // Lean finds no `1` of it where the exponents do not add, which a
      // polynomial's always do.
      expectMismatch(cast('m: Zero(M), ', 'A(R, M)'));
      expectMismatch(cast('m: Monoid(M), ', 'A(R, M)'));
      expect(castsOf(cast('', 'MvPolynomial(M, R)')), hasLength(1));
      // From ℤ over a ring, as a polynomial's.
      expectMismatch(
        cast('', 'MvPolynomial(M, R)').replaceFirst('n: ℕ', 'n: ℤ'),
      );
    });

    test('a polynomial, from ℤ only over a ring (0.138.0)', () {
      const polynomial =
          'extern class Semiring(R: Type) → Type = Semiring\n'
          'extern Polynomial(R: Type, i: Semiring(R)) → Type = Polynomial\n'
          'extern RingToSemiring({R: Type}, self: Ring(R)) → Semiring(R) = '
          'Ring.toSemiring\n\n';
      expect(
        castsOf(
          '${polynomial}theorem t(R: Type, i: Semiring(R), n: ℕ, '
          'p: Polynomial(R)): (n: Polynomial(R)) = p',
        ),
        hasLength(1),
      );
      expect(
        castsOf(
          '${polynomial}theorem t(R: Type, i: Ring(R), z: ℤ, '
          'p: Polynomial(R)): (z: Polynomial(R)) = p',
        ),
        hasLength(1),
      );
      expectMismatch(
        '${polynomial}theorem t(R: Type, i: Semiring(R), z: ℤ, '
        'p: Polynomial(R)): (z: Polynomial(R)) = p',
      );
      // `[Semiring R] [IntCast R]` gives `R` the cast, but not `R[X]`.
      expectMismatch(
        '${polynomial}extern class IntCast(R: Type) → Type = IntCast\n\n'
        'theorem t(R: Type, i: Semiring(R), j: IntCast(R), z: ℤ, '
        'p: Polynomial(R)): (z: Polynomial(R)) = p',
      );
      // Nor does a ring beside the semiring the polynomials are over.
      for (final type in ['Polynomial(R){i}', 'Polynomial(R)']) {
        expectMismatch(
          '${polynomial}theorem t(R: Type, i: Semiring(R), j: Ring(R), z: ℤ, '
          'p: $type): (z: $type) = p',
        );
      }
      const ring = 'Polynomial(R){RingToSemiring{j}}';
      expect(
        castsOf(
          '${polynomial}theorem t(R: Type, i: Semiring(R), j: Ring(R), z: ℤ, '
          'p: $ring): (z: $ring) = p',
        ),
        hasLength(1),
      );
    });

    test('matrices and functions, by their entries', () {
      expect(
        castsOf(
          'theorem t(ι: Type(u), R: Type(v), d: DecidableEq(ι), '
          'i: CommRing(R), M: Matrix(ι, ι, R), n: ℕ): '
          '(n: Matrix(ι, ι, R)) = M',
        ),
        ['n: Matrix(ι, ι, R)'],
      );
      expect(
        castsOf(
          'theorem t(ι: Type(u), R: Type(v), i: Ring(R), f: ι → R, z: ℤ): '
          '(z: ι → R) = f',
        ),
        hasLength(1),
      );
      expectMismatch(
        'theorem t(ι: Type(u), R: Type(v), f: ι → R, n: ℕ): (n: ι → R) = f',
      );
      // A matrix that is not square has no 1.
      expectMismatch(
        'theorem t(ι: Type(u), d: DecidableEq(ι), κ: Type(u), R: Type(v), '
        'i: CommRing(R), M: Matrix(ι, κ, R), n: ℕ): (n: Matrix(ι, κ, R)) = M',
      );
    });

    test('a matrix only with decidable equality of its indices', () {
      expectMismatch(
        'theorem t(ι: Type, R: Type, i: CommRing(R), M: Matrix(ι, ι, R), '
        'n: ℕ): (n: Matrix(ι, ι, R)) = M',
      );
      for (final index in ['Fin(3)', 'ℕ', 'Fin(2) × ℤ', 'κ', 'κ × Fin(2)']) {
        expect(
          castsOf(
            'theorem t(κ: Type, o: LinearOrder(κ), R: Type, i: CommRing(R), '
            'M: Matrix($index, $index, R), n: ℕ): '
            '(n: Matrix($index, $index, R)) = M',
          ),
          hasLength(1),
          reason: index,
        );
      }
      expectMismatch(
        'theorem t(R: Type, i: CommRing(R), M: Matrix(ℝ, ℝ, R), n: ℕ): '
        '(n: Matrix(ℝ, ℝ, R)) = M',
      );
    });

    test('…and a zero of its entries, which a bare NatCast does not give', () {
      const natCast = 'extern class NatCast(R: Type(u)) → Type(u) = NatCast\n';
      const zero = 'extern class Zero(R: Type(u)) → Type(u) = Zero\n';
      expectMismatch('''
${natCast}theorem t(ι: Type, d: DecidableEq(ι), R: Type, i: NatCast(R), M: Matrix(ι, ι, R), n: ℕ): (n: Matrix(ι, ι, R)) = M
''');
      expect(
        castsOf('''
$natCast${zero}theorem t(ι: Type, d: DecidableEq(ι), R: Type, z: Zero(R), i: NatCast(R), M: Matrix(ι, ι, R), n: ℕ): (n: Matrix(ι, ι, R)) = M
'''),
        hasLength(1),
      );
    });
  });

  group('an instance in scope', () {
    test('of a family whose argument the type tells', () {
      expect(
        castsOf(
          'theorem t(ι: Type, π: ι → Type, i: (j: ι) → Ring(π(j)), k: ι, '
          'n: ℕ, x: π(k)): (n: π(k)) = x',
        ),
        hasLength(1),
      );
    });

    test('but no function whose argument nothing tells', () {
      expectMismatch(
        'theorem t(R: Type, mk: ℕ → Ring(R), n: ℕ, x: R): (n: R) = x',
      );
    });
  });

  test('a declared coercion comes before Lean\'s cast, ascribed too', () {
    const decls = '''
extern ENat → Type = ENat
extern shifted(n: ℕ) → ENat = Foo.shifted
coercion shifted
''';
    expect(castsOf('$decls\ntheorem t(n: ℕ, x: ENat): (n: ENat) = x'), isEmpty);
    expect(
      hashOf('$decls\ntheorem t(n: ℕ, x: ENat): (n: ENat) = x', 't'),
      hashOf('$decls\ntheorem t(n: ℕ, x: ENat): shifted(n) = x', 't'),
    );
  });

  group('a cast in a premise', () {
    const fine =
        'extern Fine({R: Type}, x: R) → Prop = Foo.Fine\n'
        'extern use({R: Type}, i: Ring(R), {n: ℕ}, h: Fine((n: R))) → Prop '
        '= Foo.use\n';

    test('solves the number cast', () {
      final c = compileOne(
        '${fine}theorem t(R: Type, i: Ring(R), k: ℕ, h: Fine((k: R))): '
        'use(h)',
      );
      expectClean(c);
    });

    test('but not by an integer', () {
      expectMismatch(
        '${fine}theorem t(R: Type, i: Ring(R), z: ℤ, h: Fine((z: R))): '
        'use(h)',
      );
    });
  });

  group('the generated Lean', () {
    /// The generated Lean of [source], which must compile.
    String leanOf(String source) {
      final c = compileOne(source);
      expectClean(c);
      final env = c.environment;
      return LeanCodegen(
        typeOf: (r) => env[r]?.type,
        structureOf: env.structure,
        externOf: env.extern,
        planner: ProofPlanner(),
      ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    }

    test('casts, and states a numeral\'s type below the cast', () {
      final lean = leanOf(
        'theorem t(R: Type, i: Ring(R), n: ℕ): ((3: ℕ): R) = (n: R)\n',
      );
      expect(lean, contains('(↑n : R)'));
      // `(↑3 : R)` is the numeral 3 at `R` to Lean, not a cast.
      expect(lean, contains('(↑(3 : ℕ) : R)'));
    });

    test('states it in every operand that does not tell its type', () {
      // `(↑(max 2 3 - 5) : ℝ)` is -2 to Lean, a real difference; the cast
      // of the natural one is 0.
      expect(
        leanOf('theorem t: ((max(2, 3) - 5: ℕ): ℝ) = 0\n'),
        contains('(↑(max (2 : ℕ) (3 : ℕ) - (5 : ℕ)) : ℝ)'),
      );
      expect(
        leanOf('theorem t(s: Finset(ℕ)): ((∑ i ∈ s: 1 - 2: ℕ): ℝ) = 0\n'),
        contains('(1 : ℕ) - (2 : ℕ)'),
      );
      expect(
        leanOf('theorem t(n: ℕ): ((2 ^ n: ℕ): ℝ) = 1\n'),
        contains('(2 : ℕ) ^ n'),
      );
      expect(
        leanOf('theorem t(p: Prop): ((if p then 1 else 2: ℕ): ℝ) = 1\n'),
        allOf(contains('then (1 : ℕ)'), contains('else (2 : ℕ)')),
      );
    });

    test('leaves one that does as it is', () {
      expect(
        leanOf(
          'theorem t(n: ℕ, s: Finset(ℕ)): '
          '((n - 1: ℕ): ℝ) = ((card(s) + 2: ℕ): ℝ)\n',
        ),
        allOf(contains('(↑(n - 1) : ℝ)'), isNot(contains(': ℕ) :'))),
      );
    });

    test('imports the instances of a cast to a matrix or a function', () {
      final matrix = leanOf(
        'theorem t(ι: Type, d: DecidableEq(ι), R: Type, i: CommRing(R), '
        'M: Matrix(ι, ι, R), n: ℕ): (n: Matrix(ι, ι, R)) = M\n',
      );
      expect(matrix, contains('import Mathlib.Data.Matrix.Diagonal\n'));
      final function = leanOf(
        'theorem t(ι: Type, R: Type, i: Ring(R), f: ι → R, n: ℕ): '
        '(n: ι → R) = f\n',
      );
      expect(function, contains('import Mathlib.Data.Nat.Cast.Pi\n'));
      final ring = leanOf(
        'theorem t(R: Type, i: Ring(R), x: R, n: ℕ): (n: R) = x\n',
      );
      expect(ring, isNot(contains('Cast.Pi')));
    });
  });
}
