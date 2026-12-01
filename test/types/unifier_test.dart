// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/ir/ir_term.dart';
import 'package:prooflang/src/types/unifier.dart';
import 'package:test/test.dart';

/// The front end's unifier (since 0.52.0): Miller patterns and flexible
/// universe levels.
void main() {
  const alpha = IrConst(ConstRef('M', 'α'));
  const f = IrConst(ConstRef('M', 'f'));

  test('a pattern is the other side abstracted, typed as its binder', () {
    // `(x: α) → ?m x  =?=  (x: α) → Prop`: ?m := λ x: α, Prop.
    final meta = MetaContext();
    final u = Unifier(meta);
    final m = meta.fresh();
    expect(
      u.unify(
        IrPi(IrBinder('x', alpha), IrApp(m, const IrBVar(0, 'x'))),
        const IrPi(IrBinder('x', alpha), IrSort.prop),
      ),
      isTrue,
    );
    expect(meta.instantiate(m), const IrLam(IrBinder('x', alpha), IrSort.prop));
  });

  test('a binder type that is a hole on one side comes from the other', () {
    final meta = MetaContext();
    final u = Unifier(meta);
    final m = meta.fresh();
    u.unify(
      IrPi(const IrBinder('x', IrHole()), IrApp(m, const IrBVar(0, 'x'))),
      const IrPi(IrBinder('x', alpha), IrSort.prop),
    );
    expect(meta.instantiate(m), const IrLam(IrBinder('x', alpha), IrSort.prop));
  });

  test('a pattern solution is η-reduced: `f`, not `λ x, f x`', () {
    // What first-order unification found before 0.52.0.
    final meta = MetaContext();
    final u = Unifier(meta);
    final m = meta.fresh();
    expect(
      u.unify(
        IrPi(IrBinder('x', alpha), IrApp(m, const IrBVar(0, 'x'))),
        const IrPi(IrBinder('x', alpha), IrApp(f, IrBVar(0, 'x'))),
      ),
      isTrue,
    );
    expect(meta.instantiate(m), f);
  });

  test('a used constant\'s level is flexible, the declaration\'s not', () {
    final u = Unifier(MetaContext())..ownLevels.add('v');
    const used = IrSort(LevelParam('u'));
    const own = IrSort(LevelParam('v'));
    expect(u.unify(used, const IrSort(LevelNat(3))), isTrue);
    expect(u.unify(own, const IrSort(LevelNat(3))), isFalse);
    // Never `Prop` when it is at least 1, whatever `u` is.
    expect(
      u.unify(
        const IrSort(LevelMax(LevelNat(1), LevelParam('u'))),
        IrSort.prop,
      ),
      isFalse,
    );
    expect(
      u.unify(const IrSort(LevelSucc(LevelParam('u'))), IrSort.prop),
      isFalse,
    );
  });
}
