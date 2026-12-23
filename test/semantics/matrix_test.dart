// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Matrices as Mathlib's (since 0.136.0): over index and entry types of any
/// universes, a function of their indices (`M(i, j)`), and `det` at an
/// explicit instance. `test/lean/import_roundtrip_casts_test.dart` checks
/// Mathlib's own theorems on them with Lean.
void main() {
  /// The generated Lean of [source], which must compile.
  String leanOf(String source) {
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

  test('indices and entries of three universes', () {
    expectClean(
      compileOne(
        'theorem t(m: Type(u), n: Type(v), α: Type(w), '
        'M: Matrix(m, n, α)): transpose(transpose(M)) = M',
      ),
    );
  });

  test('a matrix lives in the largest of its universes', () {
    expectClean(
      compileOne(
        'theorem t(m: Type(u), n: Type(v), α: Type(w), '
        'F: Type(max(max(u, v), w)) → Prop): F(Matrix(m, n, α)) → '
        'F(Matrix(m, n, α))',
      ),
    );
  });

  group('an entry', () {
    test('of a matrix, and of one a function gives', () {
      final lean = leanOf(
        'theorem t(m: Type(u), n: Type(v), α: Type(w), '
        'M: Matrix(m, n, α), i: m, j: n): transpose(M)(j, i) = M(i, j)\n',
      );
      expect(lean, contains('M i j'));
    });

    test('of a row of it', () {
      expectClean(
        compileOne(
          'theorem t(m: Type, n: Type, M: Matrix(m, n, ℤ), i: m, '
          'v: n → ℤ, h: M(i) = v, j: n): M(i, j) = v(j)',
        ),
      );
    });

    test('at an index of the wrong type is refused', () {
      expect(
        errorCodes(
          compileOne(
            'theorem t(m: Type, n: Type, M: Matrix(m, n, ℤ), i: m, j: n): '
            'M(j, i) = 0',
          ),
        ),
        [TypeCodes.typeMismatch.id],
      );
    });

    test('at a third index is refused', () {
      expect(
        errorCodes(
          compileOne(
            'theorem t(m: Type, M: Matrix(m, m, ℤ), i: m): M(i, i, i) = 0',
          ),
        ),
        [TypeCodes.tooManyArguments.id],
      );
    });
  });

  group('det', () {
    test('of an index and entry type of two universes', () {
      final lean = leanOf(
        'theorem t(n: Type(u), R: Type(v), d: DecidableEq(n), f: Fintype(n), '
        'r: CommRing(R), M: Matrix(n, n, R)): det(transpose(M)) = det(M)\n',
      );
      expect(lean, contains('Matrix.det M'));
    });

    test('takes its instances in braces, in Lean\'s order', () {
      // Two decidable equalities, `det` at each.
      final lean = leanOf(
        'theorem t(n: Type, R: Type, d: DecidableEq(n), e: DecidableEq(n), '
        'f: Fintype(n), r: CommRing(R), M: Matrix(n, n, R)): '
        'det{d}(M) = det{e}(M)\n',
      );
      expect(
        lean,
        contains('@Matrix.det n d _ R _ M = @Matrix.det n e _ R _ M'),
      );
    });
  });
}
