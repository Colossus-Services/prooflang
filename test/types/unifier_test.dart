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

  test('closed numeral arithmetic at ℕ is its value (since 0.54.0)', () {
    const nat = IrConst(ConstRef.std('ℕ'));
    IrTerm lit(int n) => IrNatLit(BigInt.from(n), nat);
    final u = Unifier(MetaContext());
    expect(u.unify(IrBinary(IrBinaryOp.add, lit(0), lit(1)), lit(1)), isTrue);
    expect(u.unify(IrBinary(IrBinaryOp.mul, lit(2), lit(3)), lit(6)), isTrue);
    expect(u.unify(IrBinary(IrBinaryOp.add, lit(1), lit(1)), lit(3)), isFalse);
  });

  test('a numeral against `t + c` is `t` against the difference', () {
    const nat = IrConst(ConstRef.std('ℕ'));
    IrTerm lit(int n) => IrNatLit(BigInt.from(n), nat);
    final meta = MetaContext();
    final u = Unifier(meta);
    final m = meta.fresh();
    expect(u.unify(lit(1), IrBinary(IrBinaryOp.add, m, lit(1))), isTrue);
    expect(meta.instantiate(m), lit(0));
    // `0` is never `t + 1`.
    final m2 = meta.fresh();
    expect(u.unify(lit(0), IrBinary(IrBinaryOp.add, m2, lit(1))), isFalse);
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
