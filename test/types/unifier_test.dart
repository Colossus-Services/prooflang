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

  group('since 0.65.0', () {
    // Locals x: α and y: T(x), as a declaration's parameters are.
    const x = IrFVar(1, 'x');
    const y = IrFVar(2, 'y');
    const t = IrConst(ConstRef('M', 'T'));
    final types = <int, IrTerm>{1: alpha, 2: const IrApp(t, x)};

    test('a pattern over locals is solved after first-order fails', () {
      // `?m x y =?= α`: ?m := λ x: α ↦ λ y: T(x) ↦ α, the second binder
      // over the λ's own `x`, as Lean's `fun x (y : T x) => α`.
      final meta = MetaContext();
      final u = Unifier(meta, localType: (id) => types[id]);
      final m = meta.fresh();
      expect(u.unify(IrApp(IrApp(m, x), y), alpha), isTrue);
      expect(
        meta.instantiate(m),
        const IrLam(
          IrBinder('x', alpha),
          IrLam(IrBinder('y', IrApp(t, IrBVar(0, 'x'))), alpha),
        ),
      );
    });

    test('first-order unification still comes first', () {
      // `?m x =?= f x`: ?m := f, as before (not λ x ↦ f x — the same once
      // η-reduced — nor anything else).
      final meta = MetaContext();
      final u = Unifier(meta, localType: (id) => types[id]);
      final m = meta.fresh();
      expect(u.unify(IrApp(m, x), const IrApp(f, x)), isTrue);
      expect(meta.instantiate(m), f);
    });

    test('a transparent extern unfolds only fully applied', () {
      // R := λ a b ↦ L(b, a); `R(p, q) =?= L(q, p)`, but the spine's `R p`
      // against `L q` is not unfolded (it is no full application).
      const r = ConstRef('M', 'R');
      const l = IrConst(ConstRef('M', 'L'));
      const p = IrConst(ConstRef('M', 'p'));
      const q = IrConst(ConstRef('M', 'q'));
      var asked = 0;
      final meta = MetaContext();
      final u = Unifier(
        meta,
        unfoldingOf: (ref) {
          if (ref != r) return null;
          asked++;
          return const IrLam(
            IrBinder('a', alpha),
            IrLam(
              IrBinder('b', alpha),
              IrApp(IrApp(l, IrBVar(0, 'b')), IrBVar(1, 'a')),
            ),
          );
        },
      );
      expect(
        u.unify(
          const IrApp(IrApp(IrConst(r), p), q),
          const IrApp(IrApp(l, q), p),
        ),
        isTrue,
      );
      // An opaque `L` against an unfolding that is no `L(q, p)` fails.
      expect(
        u.unify(
          const IrApp(IrApp(IrConst(r), p), q),
          const IrApp(IrApp(l, p), q),
        ),
        isFalse,
      );
      expect(asked, greaterThan(0));
    });
  });
}
