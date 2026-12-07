// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Since 0.78.0 the checker unfolds a non-recursive definition as Lean's
/// elaborator does (`Order.Preimage(f, s)(x, y)` is `s(f(x), f(y))`), and
/// meets `¬p` with `p → False`, Lean's definition of `Not`.
void main() {
  test(
    'a hypothesis whose type is a definition of a function type applies',
    () {
      // `r: Rel(α)`, `Rel(α)` defined as `α → α → Prop`: before 0.78.0 `r`
      // was no function (PL3002).
      expectClean(
        compileOne('''
definition Rel(α: Type) → Type: α → α → Prop
theorem t(α: Type, r: Rel(α), a: α): r(a, a) → r(a, a)
'''),
      );
    },
  );

  test('a recursive definition does not unfold', () {
    final c = compileOne('''
definition count(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        k + 1 ↦ count(k) + 1
''');
    expectClean(c);
    expect(c.environment.unfolding(const ConstRef('M', 'count')), isNull);
  });

  test('a non-recursive one unfolds to λ params ↦ body', () {
    final c = compileOne('definition Twice(n ∈ ℕ) → ℕ: n + n\n');
    expectClean(c);
    expect(c.environment.unfolding(const ConstRef('M', 'Twice')), isA<IrLam>());
  });

  test('¬p meets p → False, both ways', () {
    // `h: (∀ x: α: False) → False` given where `¬(∀ x: α: False)` is
    // expected (`Classical.choice_of_byContradiction'`), and the converse.
    expectClean(
      compileOne('''
definition id_prop(p: Prop, q: p) → p: q
theorem t(α: Type, h: (∀ x ∈ α: false) → false): ¬(∀ x ∈ α: false)
proof t: by: exact h
definition u(α: Type, h: ¬(∀ x ∈ α: false)) → ((∀ x ∈ α: false) → false): h
definition v(α: Type, h: (∀ x ∈ α: false) → false) → ¬(∀ x ∈ α: false): h
'''),
    );
  });
}
