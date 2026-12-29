// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// Definitions by cases (since 0.150.0): what Lean makes of a `match`, a
/// type's `casesOn` or a constant `f.match_1`, reduces at a value whose form
/// one of its cases has, as Lean's does, and nowhere else.
void main() {
  // `Family(n)` is another type for each `n`, so a value of one is taken for a
  // value of another only where the two numbers meet.
  const base = '''
extern Family(n: ℕ) → Type = Family

extern Shape → Type = Shape

extern First → Shape = Shape.first

extern Second → Shape = Shape.second

extern Third(n: ℕ) → Shape = Shape.third

extern Cases({motive: (t: Shape) → Type}, t: Shape, first: motive(First), second: motive(Second), third: (n: ℕ) → motive(Third(n))) → motive(t) = Shape.casesOn

extern NatCases({motive: (t: ℕ) → Type}, t: ℕ, zero: motive(0), succ: (n: ℕ) → motive(n + 1)) → motive(t) = Nat.casesOn

extern FinMk({n: ℕ}, val: ℕ, isLt: val < n) → Fin(n) = Fin.mk

extern Two(motive: (x: Fin(2)) → Type, a: Fin(2), h_1: (x: (0: ℕ) < 2) → motive(FinMk(0, x)), h_2: (x: (1: ℕ) < 2) → motive(FinMk(1, x))) → motive(a) = Foo.two.match_1

extern FinCases({n: ℕ}, {motive: (t: Fin(n)) → Type}, t: Fin(n), mk: (val: ℕ) → (isLt: val < n) → motive(FinMk(val, isLt))) → motive(t) = Fin.casesOn

extern Otherwise(motive: (x: ℕ) → Type, a: ℕ, h_1: motive(2), h_2: (x: ℕ) → motive(x)) → motive(a) = Foo.otherwise.match_1

extern OtherShape(motive: (x: Shape) → Type, a: Shape, h_1: motive(First), h_2: (x: Shape) → motive(x)) → motive(a) = Foo.otherShape.match_1

extern Both(motive: (x: Shape) → (y: Shape) → Type, a: Shape, b: Shape, h_1: motive(First, First), h_2: (n: ℕ) → motive(First, Third(n)), h_3: (y: Shape) → motive(Second, y)) → motive(a, b) = Foo.both.match_1

extern Overlapping(motive: (x: Shape) → Type, a: Shape, h_1: motive(First), h_2: (x: Shape) → (other: x ≠ First) → motive(x)) → motive(a) = Foo.overlapping.match_1

extern NotCases({motive: (t: Shape) → Type}, t: Shape, first: motive(First), second: motive(Second), third: (n: ℕ) → motive(Third(n))) → motive(t) = Shape.other
''';

  /// Whether a value of `Family(from)` is taken where one of `Family(to)` is
  /// wanted, under the variables below.
  bool meets(String from, String to) {
    final c = compileOne('''
$base
theorem t(s: Shape, i: Fin(2), a: ℕ, b: ℕ, f: (n: ℕ) → ℕ, g: (z: Shape) → ℕ, v: Family($from), k: (w: Family($to)) → ℕ): k(v) = 0
''');
    final codes = errorCodes(c);
    expect(codes, anyOf(isEmpty, everyElement('PL3001')), reason: '$codes');
    return codes.isEmpty;
  }

  String cases(String value, {String name = 'Cases'}) =>
      '$name{motive := λ x: Shape ↦ ℕ}($value, a, b, λ n: ℕ ↦ f(n))';

  test('the case of a constructor is what its name says', () {
    expect(meets(cases('First'), 'a'), isTrue);
    expect(meets(cases('Second'), 'b'), isTrue);
    expect(meets(cases('First'), 'b'), isFalse);
  });

  test('a case takes the arguments of its constructor', () {
    expect(meets(cases('Third(5)'), 'f(5)'), isTrue);
    expect(meets(cases('Third(5)'), 'f(4)'), isFalse);
  });

  test('a value of no known form decides nothing', () {
    expect(meets(cases('s'), 'a'), isFalse);
  });

  test('only what Lean names as a case analysis is one', () {
    expect(meets(cases('First', name: 'NotCases'), 'a'), isFalse);
  });

  test('a natural number is zero or a successor', () {
    String natCases(String n) =>
        'NatCases{motive := λ x: ℕ ↦ ℕ}($n, a, λ n: ℕ ↦ f(n))';
    expect(meets(natCases('0'), 'a'), isTrue);
    expect(meets(natCases('3'), 'f(2)'), isTrue);
    expect(meets(natCases('b + 1'), 'f(b)'), isTrue);
    expect(meets(natCases('b + 2'), 'f(b + 1)'), isTrue);
    expect(meets(natCases('b'), 'a'), isFalse);
    expect(meets(natCases('3'), 'f(3)'), isFalse);
  });

  group('an element of `Fin n`', () {
    String two(String i) =>
        'Two(λ x: Fin(2) ↦ ℕ, $i, λ x: (0: ℕ) < 2 ↦ a, λ x: (1: ℕ) < 2 ↦ b)';

    test('is the numeral it is written as', () {
      expect(meets(two('(0: Fin(2))'), 'a'), isTrue);
      expect(meets(two('(1: Fin(2))'), 'b'), isTrue);
      expect(meets(two('(1: Fin(2))'), 'a'), isFalse);
      expect(meets(two('i'), 'a'), isFalse);
    });

    test('has the value of its numeral, below the bound alone', () {
      String value(String n, String i) =>
          'FinCases{motive := λ x: Fin($n) ↦ ℕ}($i, '
          'λ v: ℕ ↦ λ h: v < $n ↦ f(v))';
      expect(meets(value('a + 2', '(1: Fin(a + 2))'), 'f(1)'), isTrue);
      // `5 : Fin (a + 2)` is `5` modulo `a + 2`.
      expect(meets(value('a + 2', '(5: Fin(a + 2))'), 'f(5)'), isFalse);
    });
  });

  test('a case for any other value waits until the first is ruled out', () {
    String otherwise(String n) => 'Otherwise(λ x: ℕ ↦ ℕ, $n, a, λ x: ℕ ↦ f(x))';
    expect(meets(otherwise('2'), 'a'), isTrue);
    expect(meets(otherwise('2'), 'f(2)'), isFalse);
    expect(meets(otherwise('1'), 'f(1)'), isTrue);
    expect(meets(otherwise('b + 3'), 'f(b + 3)'), isTrue);
    // `b` and `b + 1` may be 2.
    expect(meets(otherwise('b'), 'f(b)'), isFalse);
    expect(meets(otherwise('b + 1'), 'f(b + 1)'), isFalse);
  });

  test('a constant no case names may be any constructor', () {
    String other(String s) =>
        'OtherShape(λ x: Shape ↦ ℕ, $s, a, λ x: Shape ↦ g(x))';
    expect(meets(other('First'), 'a'), isTrue);
    // The checker does not know `Second` for a constructor from its name.
    expect(meets(other('Second'), 'g(Second)'), isFalse);
    expect(meets(other('s'), 'g(s)'), isFalse);
  });

  test('two values are looked at together', () {
    String both(String s, String t) =>
        'Both(λ x: Shape ↦ λ y: Shape ↦ ℕ, $s, $t, a, λ n: ℕ ↦ f(n), '
        'λ y: Shape ↦ b)';
    expect(meets(both('First', 'First'), 'a'), isTrue);
    expect(meets(both('First', 'Third(7)'), 'f(7)'), isTrue);
    expect(meets(both('Second', 's'), 'b'), isTrue);
    expect(meets(both('First', 's'), 'a'), isFalse);
  });

  test('a case that takes a proof beside its pattern is not read', () {
    const other =
        'Overlapping(λ x: Shape ↦ ℕ, First, a, '
        'λ x: Shape ↦ λ h: x ≠ First ↦ g(x))';
    expect(meets(other, 'a'), isFalse);
  });
}
