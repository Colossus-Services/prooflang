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
