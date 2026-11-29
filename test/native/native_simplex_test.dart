// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/native/native_simplex.dart';
import 'package:test/test.dart';

/// The exact simplex behind the native `linarith`'s certificates.
void main() {
  Rational r(int n, [int d = 1]) => Rational(BigInt.from(n), BigInt.from(d));

  /// [rows] of ints as the solver takes them.
  List<List<Rational>> system(List<List<int>> rows) => [
    for (final row in rows) [for (final x in row) r(x)],
  ];

  /// Whether [x] solves [rows] (`A x = b`) with `x ≥ 0`.
  bool solves(List<Rational> x, List<List<int>> rows) {
    if (x.any((v) => v.isNegative)) return false;
    for (final row in rows) {
      var sum = Rational.zero;
      for (var j = 0; j < x.length; j++) {
        sum = sum + r(row[j]) * x[j];
      }
      if (sum != r(row.last)) return false;
    }
    return true;
  }

  group('Rational', () {
    test('is kept in lowest terms, the denominator positive', () {
      expect(r(2, 4), r(1, 2));
      expect(r(3, -6), r(-1, 2));
      expect(r(-3, -6).denominator, BigInt.two);
      expect(r(0, 5), Rational.zero);
      expect(r(1, 3) + r(1, 6), r(1, 2));
      expect(r(1, 2) - r(3, 4), r(-1, 4));
      expect(r(2, 3) * r(9, 4), r(3, 2));
      expect(r(1, 2) / r(1, 4), r(2));
      expect(r(1, 3).compareTo(r(1, 2)), lessThan(0));
    });

    test('a zero denominator is refused', () {
      expect(() => r(1, 0), throwsArgumentError);
    });
  });

  group('nonnegativeSolution', () {
    test('a square system', () {
      // x + y = 2, x − y = 0.
      const rows = [
        [1, 1, 2],
        [1, -1, 0],
      ];
      final x = nonnegativeSolution(system(rows));
      expect(x, [r(1), r(1)]);
    });

    test('a row with a negative right side is flipped', () {
      const rows = [
        [-2, -3],
      ];
      final x = nonnegativeSolution(system(rows));
      expect(x, [r(3, 2)]);
    });

    test('redundant rows, and more variables than rows', () {
      const rows = [
        [1, 1, 1, 3],
        [2, 2, 2, 6],
      ];
      final x = nonnegativeSolution(system(rows))!;
      expect(solves(x, rows), isTrue);
    });

    test('an infeasible system: no nonnegative solution', () {
      // x + y = −1 has solutions, none of them nonnegative.
      expect(
        nonnegativeSolution(
          system(const [
            [1, 1, -1],
          ]),
        ),
        isNull,
      );
      // x = 1 and x = 2.
      expect(
        nonnegativeSolution(
          system(const [
            [1, 1],
            [1, 2],
          ]),
        ),
        isNull,
      );
    });

    test('a Farkas certificate: x ≤ 6 from x + y ≤ 10 and x − y ≤ 2', () {
      // The facts 10 − x − y ≥ 0, 2 − x + y ≥ 0 and (negated goal)
      // x − 6 > 0, with λ₁, λ₂, λ₃, c ≥ 0: the x and y coefficients sum to
      // zero, the constants with c too, and c + λ₃ = 1.
      const rows = [
        [-1, -1, 1, 0, 0], // x
        [-1, 1, 0, 0, 0], // y
        [10, 2, -6, 1, 0], // constants, and c
        [0, 0, 1, 1, 1], // the scale
      ];
      final x = nonnegativeSolution(system(rows))!;
      expect(solves(x, rows), isTrue);
      expect(x, [r(1, 2), r(1, 2), r(1), r(0)]);
    });

    test('an empty system is solved by nothing', () {
      expect(nonnegativeSolution(const []), isEmpty);
    });
  });
}
