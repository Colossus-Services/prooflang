// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/ir/ir_match.dart';
import 'package:prooflang/src/ir/ir_term.dart';
import 'package:test/test.dart';

/// `irMatches` and `irOccurs` (since 0.58.0), what `prooflang find` matches
/// with.
void main() {
  const nat = IrConst(ConstRef.std('ℕ'));
  const real = IrConst(ConstRef.std('ℝ'));
  const holeTimesHole = IrBinary(IrBinaryOp.mul, IrHole(), IrHole());
  final aTimesB = const IrBinary(
    IrBinaryOp.mul,
    IrBVar(1, 'a'),
    IrBVar(0, 'b'),
  );

  test('a hole matches any term, one with loose bound variables too', () {
    expect(irMatches(holeTimesHole, aTimesB), isTrue);
    expect(
      irMatches(
        holeTimesHole,
        const IrBinary(IrBinaryOp.add, IrBVar(0, 'a'), IrBVar(0, 'a')),
      ),
      isFalse,
    );
  });

  test('a numeral matches the same numeral at any type', () {
    expect(
      irMatches(IrNatLit(BigInt.zero, nat), IrNatLit(BigInt.zero, real)),
      isTrue,
    );
    expect(
      irMatches(IrNatLit(BigInt.zero, nat), IrNatLit(BigInt.one, nat)),
      isFalse,
    );
  });

  test('an occurrence inside a match arm is found', () {
    // `match n with | 0 => 0 | _ => a * b`: `a * b` in an arm's body.
    final m = IrMatch(
      [const IrBVar(2, 'n')],
      [
        IrMatchArm(const [], [
          IrNatLit(BigInt.zero, nat),
        ], IrNatLit(BigInt.zero, nat)),
        IrMatchArm(const [IrBinder('k', nat)], const [IrBVar(0, 'k')], aTimesB),
      ],
      nat,
    );
    expect(irOccurs(holeTimesHole, m), isTrue);
    // A pattern with a match matches arm by arm.
    expect(irMatches(m, m), isTrue);
  });
}
