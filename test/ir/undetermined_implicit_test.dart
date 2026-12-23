// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/ir/ir_ops.dart';
import 'package:prooflang/src/ir/ir_term.dart';
import 'package:test/test.dart';

/// `hasUndeterminedImplicit` (since 0.63.0): which applications the
/// importer ascribes and the Lean generator gives their type.
void main() {
  const type = IrSort.type;
  const p = IrConst(ConstRef('M', 'P'));
  IrBinder implicit(String n, IrTerm t) =>
      IrBinder(n, t, info: BinderInfo.implicit);
  IrBinder instance(String n, IrTerm t) =>
      IrBinder(n, t, info: BinderInfo.instance);

  test('an implicit an explicit argument mentions is fixed', () {
    // {α : Type} → (a : α) → α
    final t = IrPi(
      implicit('α', type),
      const IrPi(IrBinder('a', IrBVar(0, 'α')), IrBVar(1, 'α')),
    );
    expect(hasUndeterminedImplicit(t, 2), isFalse);
  });

  test('one only an instance or a later parameter mentions is not', () {
    // DFunLike.coe-like: {F α} → [C F α] → (e : F) → (a : α) → α, given
    // four arguments (`a` not given).
    final c = IrApp(
      IrApp(const IrConst(ConstRef('M', 'C')), const IrBVar(1, 'F')),
      const IrBVar(0, 'α'),
    );
    final t = IrPi(
      implicit('F', type),
      IrPi(
        implicit('α', type),
        IrPi(
          instance('inst', c),
          const IrPi(
            IrBinder('e', IrBVar(2, 'F')),
            IrPi(IrBinder('a', IrBVar(2, 'α')), IrBVar(3, 'α')),
          ),
        ),
      ),
    );
    expect(hasUndeterminedImplicit(t, 4), isTrue);
    // Given `a` too, `α` is fixed by it.
    expect(hasUndeterminedImplicit(t, 5), isFalse);
  });

  test('an implicit a fixed implicit\'s type mentions is fixed', () {
    // {α : Type} → {x : α} → (h : P x) → Prop: `h` fixes `x`, whose
    // type fixes `α`.
    final t = IrPi(
      implicit('α', type),
      IrPi(
        implicit('x', const IrBVar(0, 'α')),
        IrPi(IrBinder('h', IrApp(p, const IrBVar(0, 'x'))), IrSort.prop),
      ),
    );
    expect(hasUndeterminedImplicit(t, 3), isFalse);
  });

  test('one only applied to an argument is not (since 0.71.0)', () {
    // Exists.intro-like: {α : Type} → {p : α → Prop} → (w : α) → (h : p w)
    // → Prop: `p w` has many solutions for `p`, so `h` fixes no `p`.
    final t = IrPi(
      implicit('α', type),
      IrPi(
        implicit('p', const IrPi(IrBinder('x', IrBVar(0, 'α')), IrSort.prop)),
        const IrPi(
          IrBinder('w', IrBVar(1, 'α')),
          IrPi(
            IrBinder('h', IrApp(IrBVar(1, 'p'), IrBVar(0, 'w'))),
            IrSort.prop,
          ),
        ),
      ),
    );
    expect(hasUndeterminedImplicit(t, 4), isTrue);
  });

  test('applied to variables bound inside, it is fixed for a check', () {
    // Exists.choose-like: {p : ℕ → Prop} → (h : ∃ x, p x) → ℕ: `p x`
    // under the `∃` is a Miller pattern, which Lean solves uniquely: for an
    // extern's signature check (resultFixes), it fixes `p`; for an
    // ascription, it does not (an ascription costs nothing).
    final nat = const IrConst(ConstRef('M', 'N'));
    final t = IrPi(
      implicit('p', IrPi(IrBinder('x', nat), IrSort.prop)),
      IrPi(
        IrBinder(
          'h',
          IrQuant(
            IrQuantKind.exists,
            IrBinder('x', nat),
            null,
            const IrApp(IrBVar(1, 'p'), IrBVar(0, 'x')),
          ),
        ),
        nat,
      ),
    );
    expect(hasUndeterminedImplicit(t, 2, resultFixes: true), isFalse);
    expect(hasUndeterminedImplicit(t, 2), isTrue);
  });

  test('with resultFixes, the result type fixes what it mentions', () {
    // hidden-like: {α : Sort} → {a : α} → α. The result fixes `α`, not `a`.
    final hidden = IrPi(
      implicit('α', type),
      IrPi(implicit('a', const IrBVar(0, 'α')), const IrBVar(1, 'α')),
    );
    expect(hasUndeterminedImplicit(hidden, 2, resultFixes: true), isTrue);
    // {α : Type} → Set α: fixed by the result alone, not without it.
    final empty = IrPi(implicit('α', type), IrApp(p, const IrBVar(0, 'α')));
    expect(hasUndeterminedImplicit(empty, 1, resultFixes: true), isFalse);
    expect(hasUndeterminedImplicit(empty, 1), isTrue);
  });

  test('undeterminedImplicits gives their positions (since 0.137.0)', () {
    // LinearEquiv-like: (a : ℕ) → {b : ℕ} → [L a b] → (M : Type) → Type,
    // whose `b` only the instance mentions.
    const nat = IrConst(ConstRef('M', 'N'));
    final link = IrApp(
      IrApp(const IrConst(ConstRef('M', 'L')), const IrBVar(1, 'a')),
      const IrBVar(0, 'b'),
    );
    final t = IrPi(
      const IrBinder('a', nat),
      IrPi(
        implicit('b', nat),
        IrPi(instance('i', link), const IrPi(IrBinder('M', type), type)),
      ),
    );
    expect(undeterminedImplicits(t, 4), {1});
    expect(undeterminedImplicits(t, 4, resultFixes: true), {1});
    // Not one an explicit argument's type mentions.
    final fixed = IrPi(
      implicit('α', type),
      const IrPi(IrBinder('a', IrBVar(0, 'α')), IrBVar(1, 'α')),
    );
    expect(undeterminedImplicits(fixed, 2), isEmpty);
  });
}
