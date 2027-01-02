// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/ir/ir_ops.dart';
import 'package:prooflang/src/ir/ir_term.dart';
import 'package:prooflang/src/types/unifier.dart';
import 'package:test/test.dart';

/// What a term tells of its parts (since 0.160.0 also of levels and of λs
/// applied), by which what rewrites terms passes over those it would not change.
void main() {
  const f = IrConst(ConstRef('M', 'f'));
  const x = IrFVar(1, 'x');
  const u = LevelParam('u');
  const identity = IrLam(IrBinder('y', IrSort.type), IrBVar(0, 'y'));

  /// [term] as the second argument of `f`, in both kinds of application.
  List<IrTerm> applied(IrTerm term) => [
    IrApp(IrApp(f, x), term),
    IrApp.indexed(IrApp.indexed(f, x), term),
    // Under a binder and an operator, which ask their parts.
    IrLam(
      const IrBinder('z', IrSort.prop),
      IrBinary(IrBinaryOp.eq, IrApp.indexed(f, term), x),
    ),
  ];

  test('a level is told where it is not a number', () {
    for (final t in applied(const IrSort(u))) {
      expect(t.holdsLevel, isTrue);
    }
    for (final t in applied(IrConst(f.ref, levels: const [LevelNat(0)]))) {
      expect(t.holdsLevel, isTrue, reason: 'stated for a constant');
    }
    for (final t in applied(IrSort.type)) {
      expect(t.holdsLevel, isFalse);
      expect(t.holdsRedex, isFalse);
    }
  });

  test('a λ applied is told, a λ given is not', () {
    for (final redex in [
      const IrApp(identity, x),
      IrApp.indexed(identity, x),
    ]) {
      for (final t in applied(redex)) {
        expect(t.holdsRedex, isTrue);
        expect(betaReduce(t).holdsRedex, isFalse);
      }
      expect(betaReduce(redex), x);
    }
    for (final t in applied(identity)) {
      expect(t.holdsRedex, isFalse);
      expect(betaReduce(t), same(t));
    }
  });

  test('the other facts are as they were', () {
    final t = IrApp.indexed(
      IrApp.indexed(f, const IrMVar(3)),
      const IrBVar(4, 'b'),
    );
    expect(t.holdsMVar, isTrue);
    expect(t.holdsFVar, isFalse);
    expect(t.looseBound, 5);
    expect(IrLam(const IrBinder('z', IrSort.type), t).looseBound, 4);
  });

  test('both kinds of application are one term', () {
    final [plain, indexed, _] = applied(const IrSort(u));
    expect(indexed, plain);
    expect(plain, indexed);
    expect(indexed.hashCode, plain.hashCode);
    expect(indexed.runtimeType, plain.runtimeType);
    expect({plain}, contains(indexed));
    final other = IrApp.indexed(
      IrApp.indexed(f, x),
      const IrSort(LevelParam('v')),
    );
    // Before and after both tell their hash.
    expect(indexed == other, isFalse);
    expect(indexed.hashCode, isNot(other.hashCode));
    expect(indexed == other, isFalse);
  });

  test('levels at a use: shared where no constant states one', () {
    final meta = MetaContext();
    final plain = IrApp.indexed(f, const IrSort(u));
    expect(meta.atUse(plain), IrApp(f, const IrSort(LevelParam('?u'))));
    expect(meta.atUse(plain), same(MetaContext().atUse(plain)));
    // One of its own at each use, where a constant states it.
    final stated = IrApp.indexed(
      IrConst(f.ref, levels: const [u]),
      const IrSort(u),
    );
    expect(meta.atUse(stated), isNot(meta.atUse(stated)));
    final closed = IrApp.indexed(f, IrSort.type);
    expect(meta.atUse(closed), same(closed));
  });
}
