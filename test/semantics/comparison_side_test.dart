// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// A comparison's right side is elaborated at its left side's type (since
/// 0.99.0), when both are single terms of a known type that is no number
/// type: Lean postpones a constraint that is no pattern until the other
/// side fixes it, where ProofLang's unifier would solve it at once as a
/// constant λ (`Equiv.Set.insert_symm_apply_inl`).
void main() {
  // Lean's constants, as an import declares them.
  const decls = '''
extern Subtype({α: Sort(u)}, p: α → Prop) → Sort(max(1, u)) = Subtype from Init.Prelude

extern OrInr({a: Prop}, {b: Prop}, h: b) → (a ∨ b) = Or.inr from Init.Prelude

extern SetElem({α: Type(u)}, s: Set(α)) → Type(u) = Set.Elem from Mathlib.Data.Set.CoeSort unfolds to Subtype((λ x: α ↦ x ∈ s))

extern SubtypeMk({α: Sort(u)}, {p: α → Prop}, val: α, property: p(val)) → Subtype(p) = Subtype.mk from Init.Prelude

extern SubtypeVal({α: Sort(u)}, {p: α → Prop}, self: Subtype(p)) → α = Subtype.val from Init.Prelude projects field 1 of SubtypeMk

extern SubtypeProperty({α: Sort(u)}, {p: α → Prop}, self: Subtype(p)) → p(SubtypeVal(self)) = Subtype.property from Init.Prelude projects field 2 of SubtypeMk

extern class Insert(α: outParam(Type(u)), γ: Type(v)) → Sort(max(u + 1, v + 1)) = Insert from Init.Core

extern InsertInsert({α: outParam(Type(u))}, {γ: Type(v)}, self: Insert(α, γ), a: α, a': γ) → γ = Insert.insert from Init.Core
''';

  // `Subtype.mk ↑b (Or.inr b.2) : Set.Elem (insert a s)`, its predicate
  // `?p` met at `↑b`, no pattern.
  const subtype =
      'SubtypeMk(SubtypeVal(b), (OrInr(SubtypeProperty(b)): SubtypeVal(b) '
      '= a ∨ SubtypeVal(b) ∈ s))';

  test('a right side at the left side\'s type', () {
    // The left side's type, `SetElem(insert a s)`, gives `?p` before the
    // right side's arguments: `λ x ↦ x ∈ insert a s`, which `Or.inr`'s
    // `↑b = a ∨ ↑b ∈ s` then meets. Alone, the right side took the
    // constant `λ _ ↦ ↑b = a ∨ ↑b ∈ s`, and the sides did not meet.
    final c = compileOne('''
$decls
theorem t(α: Type(u), s: Set(α), a: α, b: SetElem(s), y: SetElem(InsertInsert(a, s))): y = $subtype
''');
    expectClean(c);
    final t = declNamed(c, 'M', 't') as IrTheorem;
    expect(const IrPrinter().term(t.statement), isNot(contains('λ _')));
  });

  test('a left side with a declared coercion still meets a number', () {
    // `coercion taxicab` from `Point2`: `p ≥ n` casts `p` to `ℤ`, as
    // before; at `p`'s type, `n` would not check.
    expectClean(
      compileOne('''
structure Point2:
    x: ℤ
    y: ℤ
definition taxicab(p: Point2) → ℤ: |p.x| + |p.y|
coercion taxicab
theorem t(p: Point2, q: Point2, n ∈ ℤ, x ∈ ℝ): p ≥ n ∧ p < x ∧ p ≤ taxicab(q)
'''),
    );
  });

  test('number types still meet by a cast', () {
    // `n = x`, `ℕ` and `ℝ`: the lower side is cast, not elaborated at `ℝ`.
    final c = compileOne('theorem t(n ∈ ℕ, x ∈ ℝ): n = x\n');
    expectClean(c);
    final t = declNamed(c, 'M', 't') as IrTheorem;
    expect((t.statement as IrBinary).left, isA<IrCoe>());
  });
}
