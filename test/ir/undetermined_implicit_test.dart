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
}
