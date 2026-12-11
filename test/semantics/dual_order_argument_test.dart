// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// The messages of [c]'s PL3001 diagnostics, which the refusals below must
/// include the order-dual one among (not another mismatch's).
List<String> mismatches(Compilation c) => [
  for (final d in c.diagnostics)
    if (d.code.id == 'PL3001') d.message,
];

/// Matches a list holding the order-dual refusal's message.
final refusedAtTheDual = contains(contains('the order dual reverses it'));

/// An argument at the order dual of its parameter's type, where the
/// function's type compares the parameter by `≤`, `<`, `≥` or `>`
/// (0.106.0): the IR's relations keep no type, so the checker read
/// `h(a, b)`, Lean's `@LE.le α _ a b`, as `a ≤ b` at the order dual, which
/// Lean refuses. The call's expected type decides which reading is meant.
void main() {
  // `OrderDual`, as an import declares it.
  const orderDual = '''
extern OrderDual(α: Type(u)) → Type(u) = OrderDual unfolds to α
''';

  /// `k(h(a, b))`, `h` of type [hypothesis] given `a`, `b` of type
  /// [operands], where `k` expects a proof of [expected].
  String applied(
    String hypothesis, {
    String operands = 'OrderDual(α)',
    String expected = 'a ≤ b',
  }) =>
      '''
$orderDual
theorem t(α: Type, l: LE(α), lt: LT(α), h: $hypothesis, a: $operands, b: $operands, k: (p: $expected) → ℕ): k(h(a, b)) = 0
''';

  group('refused where the expected relation is at the order dual', () {
    test('≤', () {
      expect(
        mismatches(compileOne(applied('(x: α) → (y: α) → x ≤ y'))),
        refusedAtTheDual,
      );
    });

    test('<', () {
      expect(
        mismatches(
          compileOne(applied('(x: α) → (y: α) → x < y', expected: 'a < b')),
        ),
        refusedAtTheDual,
      );
    });

    test('>', () {
      expect(
        mismatches(
          compileOne(applied('(x: α) → (y: α) → y > x', expected: 'b > a')),
        ),
        refusedAtTheDual,
      );
    });

    test('the other way, at ≥', () {
      // `x ≥ y` at the order dual is `y ≤ x` there, the operands of `a ≤ b`
      // at α only by unfolding.
      expect(
        mismatches(
          compileOne(
            applied(
              '(x: OrderDual(α)) → (y: OrderDual(α)) → y ≥ x',
              operands: 'α',
            ),
          ),
        ),
        refusedAtTheDual,
      );
    });

    test('a relation in a later parameter', () {
      // `h(a, b)` still takes a proof of `a ≤ b` at α.
      expect(
        mismatches(
          compileOne(
            applied(
              '(x: α) → (y: α) → (q: x ≤ y) → y ≤ x',
              expected: '(q: a ≤ b) → b ≤ a',
            ),
          ),
        ),
        refusedAtTheDual,
      );
    });

    test('says how to convert', () {
      final c = compileOne(applied('(x: α) → (y: α) → x ≤ y'));
      final d = c.diagnostics.firstWhere((d) => d.code.id == 'PL3001');
      expect(d.message, contains('the order dual reverses it'));
      expect(d.hints, contains('convert it with toDual or ofDual'));
    });

    test('a named implicit, whose expected type is not read', () {
      expect(
        mismatches(
          compileOne('''
$orderDual
extern Hle({α: Type}, {l: LE(α)}, {x: α}, y: α) → (x ≤ y) = Hle
theorem t(α: Type, a: OrderDual(α), b: α, k: (p: a ≤ b) → ℕ): k(Hle{α := α, x := a}(b)) = 0
'''),
        ),
        refusedAtTheDual,
      );
    });
  });

  group('accepted', () {
    test('at the same type, or the same parity', () {
      expectClean(
        compileOne(applied('(x: α) → (y: α) → x ≤ y', operands: 'α')),
      );
      expectClean(
        compileOne(
          applied(
            '(x: α) → (y: α) → x ≤ y',
            operands: 'OrderDual(OrderDual(α))',
          ),
        ),
      );
    });

    test('where the expected relation reads at the parameter\'s type', () {
      // `b ≤ a` is read at `b`'s type, `α`, as Lean's `binop%` does, and
      // `{β}` is solved as `α` by `b`: Lean's term is `@LE.le α _ b a`.
      expectClean(
        compileOne('''
$orderDual
extern Hle({β: Type}, {l: LE(β)}, x: β, y: β) → (x ≤ y) = Hle
theorem t(α: Type, l: LE(α), b: α, a: OrderDual(α), k: (p: b ≤ a) → ℕ): k(Hle(b, a)) = 0
'''),
      );
    });

    test('a parameter no relation compares', () {
      expectClean(
        compileOne('''
$orderDual
theorem t(α: Type, f: (x: α) → ℕ, a: OrderDual(α)): f(a) = f(a)
'''),
      );
    });
  });
}
