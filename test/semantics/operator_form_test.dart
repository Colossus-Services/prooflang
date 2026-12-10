// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// An operator meets its form at a stated instance (since 0.101.0): `a ≤ b`
/// leaves its instance to Lean's search, as a hole does, so it meets
/// `le{i}(a, b)` whatever `i` is (`OrderIso`'s unfolding against
/// `OrderIso.ofUnique`'s `le{PreorderToLE{p}}`).
void main() {
  // A class with an `LE` projection, as an import declares Mathlib's.
  const preorder = '''
extern class Preorder(α: Type(u)) → Type(u) = Preorder

extern PreorderToLE({α: Type(u)}, self: Preorder(α)) → LE(α) = Preorder.toLE

extern PreorderToLT({α: Type(u)}, self: Preorder(α)) → LT(α) = Preorder.toLT
''';

  /// `h: given` passed where `expected` is.
  String passed(String given, String expected) =>
      '''
$preorder
theorem t(α: Type, p: Preorder(α), q: Preorder(α), a: α, b: α, h: $given, k: (m: $expected) → ℕ): k(h) = 0
''';

  test('a ≤ b meets le at a stated instance, both ways', () {
    expectClean(compileOne(passed('a ≤ b', 'le{PreorderToLE{p}}(a, b)')));
    expectClean(compileOne(passed('le{PreorderToLE{p}}(a, b)', 'a ≤ b')));
  });

  test('a < b meets lt at a stated instance', () {
    expectClean(compileOne(passed('a < b', 'lt{PreorderToLT{p}}(a, b)')));
  });

  test('not at other operands', () {
    expect(
      errorCodes(compileOne(passed('a ≤ b', 'le{PreorderToLE{p}}(b, a)'))),
      contains('PL3001'),
    );
  });

  test('not another operator', () {
    expect(
      errorCodes(compileOne(passed('a < b', 'le{PreorderToLE{p}}(a, b)'))),
      contains('PL3001'),
    );
  });

  test('a ≥ b meets le with its operands swapped', () {
    expectClean(compileOne(passed('a ≥ b', 'le{PreorderToLE{p}}(b, a)')));
    expect(
      errorCodes(compileOne(passed('a ≥ b', 'le{PreorderToLE{p}}(a, b)'))),
      contains('PL3001'),
    );
  });

  test('not at a constant instance, which search may not find', () {
    // `OrderDual`'s instance reverses the order: `le{dual}(a, b)` is Lean's
    // `b ≤ a`.
    final c = compileOne('''
$preorder
extern DualLE({α: Type(u)}, p: Preorder(α)) → LE(α) = OrderDual.instLE

theorem t(α: Type, p: Preorder(α), a: α, b: α, h: a ≤ b, k: (m: le{DualLE{p}}(a, b)) → ℕ): k(h) = 0
''');
    expect(errorCodes(c), contains('PL3001'));
  });

  test('not at another type than the operands\'', () {
    final c = compileOne('''
$preorder
theorem t(α: Type, β: Type, p: Preorder(β), a: α, b: α, h: a ≤ b, k: (m: le{β, PreorderToLE{p}}(a, b)) → ℕ): k(h) = 0
''');
    expect(c.hasErrors, isTrue);
  });

  test('two forms at other instances do not meet', () {
    expect(
      errorCodes(
        compileOne(
          passed('le{PreorderToLE{p}}(a, b)', 'le{PreorderToLE{q}}(a, b)'),
        ),
      ),
      contains('PL3001'),
    );
  });
}
