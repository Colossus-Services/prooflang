// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/ir/ir_ops.dart';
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

  test('sums at ℕ meet by their numerals added up (since 0.148.0)', () {
    const nat = IrConst(ConstRef.std('ℕ'));
    const n = IrFVar(1, 'n'), k = IrFVar(2, 'k');
    IrTerm lit(int v) => IrNatLit(BigInt.from(v), nat);
    IrTerm plus(IrTerm t, int v) => IrBinary(IrBinaryOp.add, t, lit(v));
    final meta = MetaContext();
    final u = Unifier(meta);
    expect(u.unify(plus(plus(n, 1), 1), plus(n, 2)), isTrue);
    expect(u.unify(plus(n, 3), plus(plus(n, 1), 2)), isTrue);
    expect(u.unify(plus(plus(n, 1), 1), plus(n, 3)), isFalse);
    expect(u.unify(plus(plus(n, 1), 1), plus(k, 2)), isFalse);
    // What is over stays with the side it is on.
    final m = meta.fresh();
    expect(u.unify(plus(m, 1), plus(n, 3)), isTrue);
    expect(meta.instantiate(m), plus(n, 2));
    // Not an addend that is no numeral, nor a numeral at another type.
    expect(
      u.unify(IrBinary(IrBinaryOp.add, plus(n, 1), k), plus(n, 2)),
      isFalse,
    );
    const real = IrConst(ConstRef.std('ℝ'));
    IrTerm one() => IrNatLit(BigInt.one, real);
    expect(
      u.unify(
        IrBinary(IrBinaryOp.add, IrBinary(IrBinaryOp.add, n, one()), one()),
        IrBinary(IrBinaryOp.add, n, IrNatLit(BigInt.two, real)),
      ),
      isFalse,
    );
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

  group('since 0.69.0', () {
    const x = IrFVar(1, 'x');
    const p = IrConst(ConstRef('M', 'p'));
    const g = IrConst(ConstRef('M', 'g'));
    final types = <int, IrTerm>{1: alpha};

    test('a failed attempt is rolled back before the next way', () {
      // `?m x =?= f p`: first-order assigns ?m := f, then fails on `x`
      // against `p`; rolled back, the pattern solves ?m := λ x: α ↦ f p.
      final meta = MetaContext();
      final u = Unifier(meta, localType: (id) => types[id]);
      final m = meta.fresh();
      expect(u.unify(IrApp(m, x), const IrApp(f, p)), isTrue);
      expect(
        meta.instantiate(m),
        const IrLam(IrBinder('x', alpha), IrApp(f, p)),
      );
    });

    test('a failure leaves no assignment', () {
      // `f(?a, x) =?= f(p, g)`: `?a := p` first, then `x` against `g`
      // fails; nothing stays assigned.
      final meta = MetaContext();
      final u = Unifier(meta);
      final a = meta.fresh();
      expect(
        u.unify(IrApp(IrApp(f, a), alpha), const IrApp(IrApp(f, p), g)),
        isFalse,
      );
      expect(meta.assignmentCount, 0);
    });

    test('rollback undoes exactly what came after the mark', () {
      final meta = MetaContext();
      final a = meta.fresh(), b = meta.fresh();
      meta.assign(a.id, alpha);
      final mark = meta.assignmentCount;
      meta.assign(b.id, f);
      meta.rollback(mark);
      expect(meta.isAssigned(a.id), isTrue);
      expect(meta.isAssigned(b.id), isFalse);
      // And may be assigned again.
      meta.assign(b.id, g);
      expect(meta.instantiate(b), g);
    });

    test('a family at a value that is no pattern is constant in it', () {
      // `?β (g p) =?= α`, ?β: Π (_: T), Sort: ?β := λ _: T ↦ α, typed as
      // ?β's own binder (Lean's constant approximation).
      const t = IrConst(ConstRef('M', 'T'));
      final meta = MetaContext();
      final u = Unifier(meta);
      final beta = meta.fresh(
        MVarOrigin.general,
        const IrPi(IrBinder('a', t), IrSort.type),
      );
      expect(u.unify(IrApp(beta, const IrApp(g, p)), alpha), isTrue);
      expect(meta.instantiate(beta), const IrLam(IrBinder('a', t), alpha));
    });

    test('without its type, a family stays unsolved', () {
      final meta = MetaContext();
      final u = Unifier(meta);
      final beta = meta.fresh();
      expect(u.unify(IrApp(beta, const IrApp(g, p)), alpha), isFalse);
      expect(meta.isAssigned(beta.id), isFalse);
    });

    test('a λ is η-equal to the function it applies', () {
      // `λ i: α ↦ f(i)` against `f`, both ways.
      final u = Unifier(MetaContext());
      const lam = IrLam(IrBinder('i', alpha), IrApp(f, IrBVar(0, 'i')));
      expect(u.unify(lam, f), isTrue);
      expect(u.unify(f, lam), isTrue);
      // Not against another function.
      expect(u.unify(lam, g), isFalse);
    });
  });

  test('a flex term the approximation cannot solve still unfolds the other '
      'side (0.74.0)', () {
    // `(b: ℕ) → (x: α) → ?m x  =?=  (b: ℕ) → (x: α) → K(b)`, `K` unfolding
    // to `ℕ` (dropping its argument): `K(b)` is no pattern's value (`b` is
    // outside it) and not closed, so only unfolding solves `?m := λ x ↦ ℕ`.
    const nat = IrConst(ConstRef('M', 'N'));
    const k = IrConst(ConstRef('M', 'K'));
    final meta = MetaContext();
    final u = Unifier(
      meta,
      unfoldingOf: (ref) =>
          ref == k.ref ? const IrLam(IrBinder('b', nat), nat) : null,
    );
    final m = meta.fresh(
      MVarOrigin.general,
      const IrPi(IrBinder('x', alpha), IrSort.type),
    );
    final flexSide = IrPi(
      const IrBinder('b', nat),
      IrPi(const IrBinder('x', alpha), IrApp(m, const IrBVar(0, 'x'))),
    );
    const rigidSide = IrPi(
      IrBinder('b', nat),
      IrPi(IrBinder('x', alpha), IrApp(k, IrBVar(1, 'b'))),
    );
    expect(u.unify(flexSide, rigidSide), isTrue);
    expect(
      meta.instantiate(m),
      isA<IrLam>().having((l) => l.body, 'body', nat),
    );
  });

  group('β-reduction at instantiation (0.97.0)', () {
    const g = IrConst(ConstRef('M', 'g'));
    const a = IrConst(ConstRef('M', 'a'));
    const b = IrConst(ConstRef('M', 'b'));
    // `λ x y ↦ g(y, x)`.
    const swap = IrLam(
      IrBinder('x', alpha),
      IrLam(
        IrBinder('y', alpha),
        IrApp(IrApp(g, IrBVar(0, 'y')), IrBVar(1, 'x')),
      ),
    );

    test('an assigned metavariable applied is β-reduced, as Lean\'s '
        'instantiateMVars', () {
      // `?C(a, b)`, `?C := λ x y ↦ g(y, x)`: `g(b, a)`, no redex.
      final meta = MetaContext();
      final m = meta.fresh();
      meta.assign(m.id, swap);
      expect(
        meta.instantiate(IrApp(IrApp(m, a), b)),
        const IrApp(IrApp(g, b), a),
      );
    });

    test('instantiateBeta reduces where the variable heads an '
        'application', () {
      // `f(#0(a), #0)` with `#0 := λ x y ↦ g(y, x)`: the applied
      // occurrence takes `a` (a λ is left, over `y`); the bare one is the
      // value.
      const body = IrApp(IrApp(f, IrApp(IrBVar(0, 'P'), a)), IrBVar(0, 'P'));
      expect(
        instantiateBeta(body, swap),
        IrApp(
          IrApp(
            f,
            const IrLam(
              IrBinder('y', alpha),
              IrApp(IrApp(g, IrBVar(0, 'y')), a),
            ),
          ),
          swap,
        ),
      );
      // Under a binder of the body, the variable is index 1 there.
      const under = IrLam(
        IrBinder('z', alpha),
        IrApp(IrApp(IrBVar(1, 'P'), IrBVar(0, 'z')), b),
      );
      expect(
        instantiateBeta(under, swap),
        const IrLam(IrBinder('z', alpha), IrApp(IrApp(g, b), IrBVar(0, 'z'))),
      );
    });
  });

  group('`≤` at `Set(T)` is `⊆` (0.116.0)', () {
    // `OrderIso(Set(α), β)` unfolds to a `RelIso` of `≤` at `Set(α)`;
    // `Set.memOrderIso_apply` states it with `⊆`, as the importer reads
    // Mathlib's `Set.instLE`.
    const s = IrConst(ConstRef('M', 's'));
    const t = IrConst(ConstRef('M', 't'));
    const setOfAlpha = IrApp(IrConst(ConstRef.std('Set')), alpha);
    const subset = IrBinary(IrBinaryOp.subset, s, t);

    test('meets `⊆` of the same operands', () {
      final u = Unifier(MetaContext());
      expect(
        u.unify(IrBinary(IrBinaryOp.le, s, t, at: setOfAlpha), subset),
        isTrue,
      );
      expect(
        u.unify(subset, IrBinary(IrBinaryOp.le, s, t, at: setOfAlpha)),
        isTrue,
      );
    });

    test('at a `Finset(T)` too, whose order is `⊆` (0.131.0)', () {
      // `Finset.mapEmbedding`'s order embedding is of `≤`; its uses, as the
      // importer reads `Finset.instPartialOrder`, are of `⊆`.
      const finsetOfAlpha = IrApp(IrConst(ConstRef.std('Finset')), alpha);
      final u = Unifier(MetaContext());
      expect(
        u.unify(IrBinary(IrBinaryOp.le, s, t, at: finsetOfAlpha), subset),
        isTrue,
      );
      expect(
        u.unify(IrBinary(IrBinaryOp.le, t, s, at: finsetOfAlpha), subset),
        isFalse,
      );
      // A `Multiset`'s `≤` counts repetitions: no `⊆`.
      const multisetOfAlpha = IrApp(IrConst(ConstRef.std('Multiset')), alpha);
      expect(
        u.unify(IrBinary(IrBinaryOp.le, s, t, at: multisetOfAlpha), subset),
        isFalse,
      );
    });

    test('nor where a local instance may provide the `≤` (0.131.0)', () {
      final u = Unifier(
        MetaContext(),
        setOperatorCompetes: (collection, operatorClass) =>
            collection == setOfAlpha && operatorClass == 'LE',
      );
      expect(
        u.unify(IrBinary(IrBinaryOp.le, s, t, at: setOfAlpha), subset),
        isFalse,
      );
    });

    test('`max` and `min` there are `∪` and `∩` (0.131.0)', () {
      IrTerm lattice(String name, IrTerm type) =>
          IrApp(IrApp(IrApp(IrConst(ConstRef.std(name)), type), s), t);
      const union = IrBinary(IrBinaryOp.union, s, t);
      const inter = IrBinary(IrBinaryOp.inter, s, t);
      const finsetOfAlpha = IrApp(IrConst(ConstRef.std('Finset')), alpha);
      final u = Unifier(MetaContext());
      for (final type in [setOfAlpha, finsetOfAlpha]) {
        expect(u.unify(lattice('max', type), union), isTrue);
        expect(u.unify(inter, lattice('min', type)), isTrue);
        expect(u.unify(lattice('max', type), inter), isFalse);
      }
      // `max` at `α` is whatever `α`'s is; a `Multiset`'s `∪` is its own.
      const multisetOfAlpha = IrApp(IrConst(ConstRef.std('Multiset')), alpha);
      for (final type in [alpha, multisetOfAlpha]) {
        expect(u.unify(lattice('max', type), union), isFalse);
      }
      // A local `Max(Set(α))` may be the one `max` takes.
      final local = Unifier(
        MetaContext(),
        setOperatorCompetes: (collection, operatorClass) =>
            collection == setOfAlpha && operatorClass == 'Max',
      );
      expect(local.unify(lattice('max', setOfAlpha), union), isFalse);
      expect(local.unify(lattice('min', setOfAlpha), inter), isTrue);
    });

    test('not of other operands, nor at another type, nor unrecorded', () {
      final u = Unifier(MetaContext());
      expect(
        u.unify(IrBinary(IrBinaryOp.le, t, s, at: setOfAlpha), subset),
        isFalse,
      );
      // `≤` at `α`: whatever `α`'s order is, not a set's inclusion.
      expect(
        u.unify(IrBinary(IrBinaryOp.le, s, t, at: alpha), subset),
        isFalse,
      );
      expect(u.unify(const IrBinary(IrBinaryOp.le, s, t), subset), isFalse);
      // `<` at `Set(α)` is no `⊆`.
      expect(
        u.unify(IrBinary(IrBinaryOp.lt, s, t, at: setOfAlpha), subset),
        isFalse,
      );
    });
  });
}
