// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// Numeric coercions as Lean's `binop%` inserts them (since 0.24.0): an
/// arithmetic expression, or a comparison's two sides, is one tree whose
/// type is the largest number type among its leaves (and the expected
/// type), and each smaller leaf is cast *at the leaf*. Each test states the
/// meaning with the casts written out (`(n: ℝ)` on a name casts that name)
/// and compares semantic hashes.
void main() {
  /// Whether theorem `t` of [a] and of [b] mean the same (equal hashes).
  void same(String a, String b) => expect(hashOf(a, 't'), hashOf(b, 't'));

  /// Whether they mean different things.
  void different(String a, String b) =>
      expect(hashOf(a, 't'), isNot(hashOf(b, 't')));

  test('1 / (n + 1) at ℝ is real division: the cast at the leaf n', () {
    same(
      'theorem t(n ∈ ℕ, x ∈ ℝ): x = 1 / (n + 1)',
      'theorem t(n ∈ ℕ, x ∈ ℝ): x = 1 / ((n: ℝ) + 1)',
    );
    // Natural division cast afterwards is a different statement: it takes
    // an explicit ascription at ℕ now.
    different(
      'theorem t(n ∈ ℕ, x ∈ ℝ): x = 1 / (n + 1)',
      'theorem t(n ∈ ℕ, x ∈ ℝ): x = (1 / (n + 1) : ℕ)',
    );
  });

  test('both sides of a comparison make one tree', () {
    same(
      'theorem t(m, n ∈ ℕ, x ∈ ℝ): n - m ≤ x',
      'theorem t(m, n ∈ ℕ, x ∈ ℝ): (n: ℝ) - (m: ℝ) ≤ x',
    );
    same(
      'theorem t(a ∈ ℤ, n ∈ ℕ): a + n = n + a',
      'theorem t(a ∈ ℤ, n ∈ ℕ): a + (n: ℤ) = (n: ℤ) + a',
    );
  });

  test('the expected type joins the tree: an ascription, a result', () {
    same(
      'theorem t(n ∈ ℕ): (n + 1 : ℝ) > 0',
      'theorem t(n ∈ ℕ): (n: ℝ) + 1 > 0',
    );
    same(
      'definition f(n ∈ ℕ) → ℝ: n / 2\ntheorem t(n ∈ ℕ): f(n) = f(n)',
      'definition f(n ∈ ℕ) → ℝ: (n: ℝ) / 2\ntheorem t(n ∈ ℕ): f(n) = f(n)',
    );
  });

  test('negation and a power base cast at the leaf; the exponent stays ℕ', () {
    same(
      'theorem t(n ∈ ℕ, x ∈ ℝ): x = -n',
      'theorem t(n ∈ ℕ, x ∈ ℝ): x = -(n: ℝ)',
    );
    same(
      'theorem t(n, k ∈ ℕ, x ∈ ℝ): x ≤ n ^ k',
      'theorem t(n, k ∈ ℕ, x ∈ ℝ): x ≤ (n: ℝ) ^ k',
    );
  });

  test('an expression all of one type is unchanged: no casts', () {
    // `n / 2` at ℕ stays natural division.
    different(
      'theorem t(n ∈ ℕ): n / 2 ≤ n',
      'theorem t(n ∈ ℕ): (n: ℝ) / 2 ≤ (n: ℝ)',
    );
    expectClean(compileOne('theorem t(n ∈ ℕ): n / 2 ≤ n\n'));
  });

  test('a call is a leaf: its argument keeps its own type', () {
    // `g(n - 1)` takes ℕ, so `n - 1` is truncated subtraction; only the
    // result is cast.
    same(
      'definition g(k ∈ ℕ) → ℕ: k\ntheorem t(n ∈ ℕ, x ∈ ℝ): x ≤ g(n - 1)',
      'definition g(k ∈ ℕ) → ℕ: k\ntheorem t(n ∈ ℕ, x ∈ ℝ): x ≤ (g(n - 1): ℝ)',
    );
  });

  test('a declared coercion applies at a leaf too', () {
    // `coercion taxicab`: `-p` and `p + 1` at ℤ are `-taxicab(p)` and
    // `taxicab(p) + 1`, as a lone `p` at ℤ is `taxicab(p)`.
    const point =
        'structure Point2:\n'
        '    x: ℤ\n'
        '    y: ℤ\n'
        'definition taxicab(p: Point2) → ℤ: |p.x| + |p.y|\n'
        'coercion taxicab\n';
    same(
      '${point}definition f(p: Point2) → ℤ: -p\ntheorem t(p: Point2): f(p) = f(p)',
      '${point}definition f(p: Point2) → ℤ: -taxicab(p)\n'
          'theorem t(p: Point2): f(p) = f(p)',
    );
    same(
      '${point}definition f(p: Point2) → ℤ: p + 1\n'
          'theorem t(p: Point2): f(p) = f(p)',
      '${point}definition f(p: Point2) → ℤ: taxicab(p) + 1\n'
          'theorem t(p: Point2): f(p) = f(p)',
    );
  });

  test('`∣` takes one number type, as in Lean: mixed sides are an error', () {
    // Lean rejects `n - 1 ∣ a` (ℕ, ℤ); a whole-side cast would be
    // `↑(n - 1) ∣ a`, truncated subtraction.
    final c = compileOne('theorem t(n ∈ ℕ, a ∈ ℤ): n - 1 ∣ a\n');
    expect(c.hasErrors, isTrue);
    expectClean(compileOne('theorem t(n ∈ ℕ, a ∈ ℤ): (n - 1 : ℤ) ∣ a\n'));
  });

  test('`|·|` on ℕ is an error, as in Lean (no `AddGroup ℕ`)', () {
    final c = compileOne('theorem t(n, m ∈ ℕ, x ∈ ℝ): |n - m| ≤ x\n');
    expect(c.hasErrors, isTrue);
    expectClean(compileOne('theorem t(n, m ∈ ℕ, x ∈ ℝ): |(n - m : ℝ)| ≤ x\n'));
  });

  test('operands of unrelated types are still an error', () {
    final c = compileOne('theorem t(n ∈ ℕ, p: Prop): n + p = n\n');
    expect(c.hasErrors, isTrue);
  });
}
