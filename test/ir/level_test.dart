// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/ir/ir_canonical.dart';
import 'package:prooflang/src/ir/ir_decl.dart';
import 'package:prooflang/src/ir/ir_json.dart';
import 'package:prooflang/src/ir/ir_ops.dart';
import 'package:prooflang/src/ir/ir_term.dart';
import 'package:test/test.dart';

const u = LevelParam('u');
const v = LevelParam('v');
const w = LevelParam('w');

/// Universe levels, and constants at stated ones (since 0.142.0).
void main() {
  group('levels', () {
    test('two that are equal at every value are equivalent', () {
      expect(
        IrLevel.equivalent(
          const LevelSucc(LevelMax(u, v)),
          const LevelMax(LevelSucc(v), LevelSucc(u)),
        ),
        isTrue,
      );
      // `u + 1` is at least 1.
      expect(
        IrLevel.equivalent(
          const LevelMax(LevelNat(1), LevelSucc(u)),
          const LevelSucc(u),
        ),
        isTrue,
      );
      expect(
        IrLevel.equivalent(
          const LevelMax(LevelMax(u, v), w),
          const LevelMax(u, LevelMax(w, v)),
        ),
        isTrue,
      );
    });

    test('two that differ at some value are not', () {
      // At `u = 0` the first is 1.
      expect(IrLevel.equivalent(const LevelMax(LevelNat(1), u), u), isFalse);
      expect(IrLevel.equivalent(const LevelMax(u, v), u), isFalse);
      expect(IrLevel.equivalent(const LevelSucc(u), u), isFalse);
    });

    test('minus is none where the level may be smaller', () {
      expect(const LevelSucc(u).minus(1), u);
      expect(const LevelNat(3).minus(2), const LevelNat(1));
      expect(u.minus(1), isNull);
      expect(const LevelMax(LevelSucc(u), v).minus(1), isNull);
      // `max(u + 1, 2)` less 1 is `max(u, 1)`.
      expect(
        IrLevel.equivalent(
          const LevelMax(LevelSucc(u), LevelNat(2)).minus(1)!,
          const LevelMax(u, LevelNat(1)),
        ),
        isTrue,
      );
    });

    test('substitution is simultaneous', () {
      const swapped = IrConst(ConstRef('M', 'C'), levels: [u, v]);
      expect(
        substituteLevels(swapped, const ['u', 'v'], const [v, u]),
        const IrConst(ConstRef('M', 'C'), levels: [v, u]),
      );
    });
  });

  group('a constant at stated levels', () {
    const ref = ConstRef('M', 'C');
    final hasher = SemanticHasher((r) => r.toString());

    /// The hash of a definition of `C` at [levels].
    String hashAt(List<IrLevel> levels) => hasher.hashDecl(
      IrDefinition(
        const ConstRef('M', 'd'),
        params: const [],
        type: IrSort.type,
        value: IrConst(ref, levels: levels),
      ),
    );

    test('is hashed by them, whatever their spelling', () {
      expect(hashAt(const [u]), isNot(hashAt(const [])));
      expect(hashAt(const [u]), isNot(hashAt(const [v])));
      expect(hashAt(const [LevelMax(u, v)]), hashAt(const [LevelMax(v, u)]));
    });

    test('survives JSON', () {
      const term = IrConst(ref, levels: [LevelSucc(u), LevelMax(u, v)]);
      expect(IrJson.decodeTerm(IrJson.term(term)), term);
      // One that states none is written as before.
      expect('${IrJson.term(const IrConst(ref))}', isNot(contains('level')));
    });

    test("a type is at the use's levels, or states none", () {
      const type = IrConst(ref, levels: [u]);
      expect(
        typeAtStatedLevels(type, const [
          'u',
        ], const IrConst(ConstRef('M', 'x'), levels: [w])),
        const IrConst(ref, levels: [w]),
      );
      expect(
        typeAtStatedLevels(type, const [
          'u',
        ], const IrConst(ConstRef('M', 'x'))),
        const IrConst(ref),
      );
    });
  });
}
