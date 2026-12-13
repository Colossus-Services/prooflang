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
final refusedAtTheDual = contains(contains('the order dual reverses'));

/// An argument at the order dual of its parameter's type, where the
/// function's type compares the parameter by `≤`, `<`, `≥` or `>`
/// (0.106.0): the checker read `h(a, b)`, Lean's `@LE.le α _ a b`, as `a ≤
/// b` at the order dual, which Lean refuses. Since 0.115.0 the relation
/// keeps its type (`IrBinary.at`): the unifier tells two relations at
/// types of another order apart, and a call's result whose relation Lean
/// would read at another type, written out, is refused, inside compound
/// types, through arithmetic, and at a type solved later too.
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
      // at α only by unfolding. Since 0.115.0 the two relations' types
      // differ where they meet: a plain mismatch.
      expect(
        mismatches(
          compileOne(
            applied(
              '(x: OrderDual(α)) → (y: OrderDual(α)) → y ≥ x',
              operands: 'α',
            ),
          ),
        ),
        isNotEmpty,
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
      expect(d.message, contains('the order dual reverses'));
      expect(d.hints, contains('convert the arguments with toDual or ofDual'));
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

  group('refused since 0.115.0', () {
    test('an order dual inside a compound type', () {
      // `x ≤ y` at `α → α`, the pointwise order, given functions into the
      // order dual: their pointwise order is the reverse.
      expect(
        mismatches(
          compileOne('''
$orderDual
theorem t(α: Type, l: LE(α), h: (x: α → α) → (y: α → α) → x ≤ y, a: α → OrderDual(α), b: α → OrderDual(α), k: (p: a ≤ b) → ℕ): k(h(a, b)) = 0
'''),
        ),
        isNotEmpty,
      );
    });

    test('an operand that only contains the parameter', () {
      // `x + c ≤ y` at α, given `a` at the order dual: Lean reads `a + c ≤
      // b` at `a`'s type.
      expect(
        mismatches(
          compileOne('''
$orderDual
theorem t(α: Type, l: LE(α), ad: AddMonoid(α), c: α, h: (x: α) → (y: α) → x + c ≤ y, a: OrderDual(α), b: OrderDual(α)): h(a, b) = h(a, b)
'''),
        ),
        refusedAtTheDual,
      );
    });

    test('a proof of the relation at the dual, equal as written', () {
      // `ha: a ≤ c` at the order dual given for `x ≤ c` at α: the two are
      // equal but for their types; the result, `P`, has no relation.
      expect(
        mismatches(
          compileOne('''
$orderDual
theorem t(α: Type, l: LE(α), c: α, P: Prop, h: (x: α) → (q: x ≤ c) → P, a: OrderDual(α), ha: a ≤ c, k: (p: P) → ℕ): k(h(a, ha)) = 0
'''),
        ),
        isNotEmpty,
      );
    });

    test('a binder relation', () {
      // `∀ x > y` compares at `y`'s type, α.
      expect(
        mismatches(
          compileOne('''
$orderDual
theorem t(α: Type, l: LT(α), P: OrderDual(α) → Prop, h: (y: α) → ∀ x > y: P(x), b: OrderDual(α)): h(b) = h(b)
'''),
        ),
        refusedAtTheDual,
      );
    });

    test('named implicits alone', () {
      expect(
        mismatches(
          compileOne('''
$orderDual
extern Hle({α: Type}, {l: LE(α)}, {x: α}, {y: α}) → (x ≤ y) = Hle
theorem t(α: Type, l: LE(α), a: OrderDual(α), b: OrderDual(α), k: (p: a ≤ b) → ℕ): k(Hle{α := α, x := a, y := b}) = 0
'''),
        ),
        refusedAtTheDual,
      );
    });

    test('a result never written against the dual, its type read', () {
      // 0.106.0's conservative reading kept: Lean would infer `p`'s type.
      expect(
        mismatches(
          compileOne('''
$orderDual
theorem t(α: Type, l: LE(α), h: (x: α) → (y: α) → x ≤ y, a: OrderDual(α), b: OrderDual(α)): h(a, b) = h(a, b)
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

    test('an order dual in a domain, which the pointwise order ignores', () {
      // `f ≤ g` at `α → β` is `β`'s order pointwise: functions from the
      // order dual compare the same way.
      expectClean(
        compileOne('''
$orderDual
theorem t(α: Type, β: Type, l: LE(β), h: (f: α → β) → (g: α → β) → f ≤ g, a: OrderDual(α) → β, b: OrderDual(α) → β, k: (p: a ≤ b) → ℕ): k(h(a, b)) = 0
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
