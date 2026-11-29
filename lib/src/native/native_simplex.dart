// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// Exact linear feasibility, for the native `linarith`'s certificates
/// (`native_real.dart`): a nonnegative solution of `A x = b` over the
/// rationals, by the simplex method's first phase.
///
/// Nothing here is trusted. A solution only proposes coefficients; the
/// proof built from them is checked by ProofLang's kernel, so a wrong
/// answer fails a proof, never verifies one. Exact arithmetic (no
/// floating point) keeps the coefficients the kernel then checks exact.
library;

/// A rational number `numerator / denominator`, in lowest terms with a
/// positive denominator.
final class Rational implements Comparable<Rational> {
  final BigInt numerator;
  final BigInt denominator;

  Rational._(this.numerator, this.denominator);

  /// `n / d` reduced; [d] must not be zero.
  factory Rational(BigInt n, [BigInt? d]) {
    d ??= BigInt.one;
    if (d == BigInt.zero) throw ArgumentError('a zero denominator');
    if (d.isNegative) {
      n = -n;
      d = -d;
    }
    final g = n.gcd(d);
    return g == BigInt.one || g == BigInt.zero
        ? Rational._(n, d)
        : Rational._(n ~/ g, d ~/ g);
  }

  factory Rational.of(int n) => Rational(BigInt.from(n));

  static final zero = Rational.of(0);
  static final one = Rational.of(1);

  bool get isZero => numerator == BigInt.zero;
  bool get isNegative => numerator.isNegative;
  bool get isPositive => numerator > BigInt.zero;

  Rational operator +(Rational o) => Rational(
    numerator * o.denominator + o.numerator * denominator,
    denominator * o.denominator,
  );
  Rational operator -(Rational o) => Rational(
    numerator * o.denominator - o.numerator * denominator,
    denominator * o.denominator,
  );
  Rational operator *(Rational o) =>
      Rational(numerator * o.numerator, denominator * o.denominator);
  Rational operator /(Rational o) =>
      Rational(numerator * o.denominator, denominator * o.numerator);
  Rational operator -() => Rational._(-numerator, denominator);

  @override
  int compareTo(Rational o) =>
      (numerator * o.denominator).compareTo(o.numerator * denominator);

  @override
  bool operator ==(Object other) =>
      other is Rational &&
      other.numerator == numerator &&
      other.denominator == denominator;

  @override
  int get hashCode => Object.hash(numerator, denominator);

  @override
  String toString() =>
      denominator == BigInt.one ? '$numerator' : '$numerator/$denominator';
}

/// The most pivots [nonnegativeSolution] makes before giving up. Bland's
/// rule never cycles, so this only bounds the time a large system takes.
const _maxPivots = 2000;

/// A solution `x ≥ 0` of `A x = b` ([rows], each `A`'s row followed by its
/// `b`, all of one length), or null when there is none (or it takes more
/// than [_maxPivots] pivots).
///
/// The first phase of the simplex method: an artificial variable per row
/// (each row's sign flipped first so `b ≥ 0`), their sum minimised by
/// pivoting with Bland's rule (the entering column and leaving row of
/// smallest index, which cannot cycle). The system is feasible exactly
/// when that minimum is zero; the basic variables then give `x`.
List<Rational>? nonnegativeSolution(List<List<Rational>> rows) {
  if (rows.isEmpty) return const [];
  final n = rows.first.length - 1;
  final m = rows.length;
  // The tableau: the n variables, then m artificials, then b.
  final t = [
    for (var i = 0; i < m; i++)
      () {
        final negate = rows[i][n].isNegative;
        Rational sign(Rational x) => negate ? -x : x;
        return [
          for (var j = 0; j < n; j++) sign(rows[i][j]),
          for (var k = 0; k < m; k++) k == i ? Rational.one : Rational.zero,
          sign(rows[i][n]),
        ];
      }(),
  ];
  final width = n + m;
  // The basis: row i's basic variable (the artificials to start).
  final basis = [for (var i = 0; i < m; i++) n + i];
  // The reduced costs of minimising the artificials' sum: each column's
  // cost is minus the sum of its entries over the rows (artificials 0),
  // and the last entry is minus the current objective.
  final cost = [
    for (var j = 0; j <= width; j++)
      j >= n && j < width
          ? Rational.zero
          : t.fold(Rational.zero, (s, row) => s - row[j]),
  ];
  for (var pivots = 0; ; pivots++) {
    if (pivots > _maxPivots) return null;
    // Bland: the first column with a negative reduced cost enters.
    final enter = Iterable<int>.generate(width)
        .firstWhere((j) => cost[j].isNegative, orElse: () => -1);
    if (enter < 0) break;
    // The ratio test; ties go to the row whose basic variable is smallest.
    var leave = -1;
    Rational? best;
    for (var i = 0; i < m; i++) {
      final a = t[i][enter];
      if (!a.isPositive) continue;
      final ratio = t[i][width] / a;
      final c = best == null ? -1 : ratio.compareTo(best);
      if (c < 0 || (c == 0 && basis[i] < basis[leave])) {
        best = ratio;
        leave = i;
      }
    }
    // Unbounded below cannot happen (the objective is a sum of
    // nonnegatives); kept as a guard.
    if (leave < 0) return null;
    _pivot(t, cost, leave, enter);
    basis[leave] = enter;
  }
  // Feasible exactly when the artificials' sum reached zero.
  if (!cost[width].isZero) return null;
  final x = List.filled(n, Rational.zero);
  for (var i = 0; i < m; i++) {
    if (basis[i] < n) x[basis[i]] = t[i][width];
  }
  return x;
}

/// Pivots the tableau [t] (and its cost row [cost]) on row [r], column
/// [c]: row r scaled to a 1 at c, the column cleared elsewhere. For
/// [nonnegativeSolution].
void _pivot(List<List<Rational>> t, List<Rational> cost, int r, int c) {
  final row = t[r];
  final p = row[c];
  for (var j = 0; j < row.length; j++) {
    row[j] = row[j] / p;
  }
  void clear(List<Rational> other) {
    final f = other[c];
    if (f.isZero) return;
    for (var j = 0; j < other.length; j++) {
      other[j] = other[j] - f * row[j];
    }
  }

  for (var i = 0; i < t.length; i++) {
    if (i != r) clear(t[i]);
  }
  clear(cost);
}
