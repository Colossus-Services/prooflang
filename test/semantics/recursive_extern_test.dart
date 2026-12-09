// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Recursive transparent externs (since 0.88.0): `extern … unfolds to
/// match n: …` states a structurally recursive Lean definition's equations
/// (`Nat.iterate`), its arms mentioning the extern itself. The checker
/// unfolds it only where the match reduces (a numeral, `t + c`), as Lean's
/// unifier does; the Lean backend checks every arm (`split <;> rfl`).
void main() {
  // Lean's `Nat.iterate` (`f^[n] a`).
  const iterate = '''
extern NatIterate({α: Sort(u)}, op: α → α, n ∈ ℕ, a: α) → α = Nat.iterate unfolds to match n:
    0 ↦ a
    k + 1 ↦ NatIterate(op, k, op(a))
''';

  /// A statement whose ascription holds only once `NatIterate(f, [count],
  /// x)` unfolds to [value] (as `Function.Iterate.rec_zero`'s does).
  String ascribed(String count, String value) =>
      '''
theorem t(α: Type, motive: α → Type, f: α → α, x: α, n ∈ ℕ, arg: motive($value)): (arg: motive(NatIterate(f, $count, x))) = arg
''';

  group('elaboration', () {
    test('the unfolding is a match mentioning the extern', () {
      final c = compileOne(iterate);
      expectClean(c);
      final e = declNamed(c, 'M', 'NatIterate') as IrExtern;
      expect(e.value, isA<IrMatch>());
      expect(referencedConstants(e.value!), contains(e.ref));
    });

    test('outside a match the extern may not mention itself', () {
      final c = compileOne(
        'extern Loop(n ∈ ℕ) → ℕ = Loop unfolds to Loop(n) + 0\n',
      );
      expect(errorCodes(c), contains('PL3008'));
      expect(
        c.diagnostics.map((d) => d.message).join(),
        contains('only as a `match`'),
      );
    });
  });

  group('elaboration, refused', () {
    test('the extern in a matched value', () {
      final c = compileOne('''
extern F(n ∈ ℕ) → ℕ = Foo.f unfolds to match F(n):
    0 ↦ 0
    k + 1 ↦ k
''');
      expect(errorCodes(c), contains('PL3008'));
      expect(
        c.diagnostics.map((d) => d.message).join(),
        contains('in a matched value'),
      );
    });

    test("in its signature, without the unfolding's reason", () {
      final c = compileOne('extern F(n ∈ ℕ, x: F(n)) → ℕ = Foo.f\n');
      expect(c.hasErrors, isTrue);
      expect(
        c.diagnostics.map((d) => d.message).join(),
        isNot(contains('only as a `match`')),
      );
    });
  });

  group('unification', () {
    test('at 0 it is its first arm', () {
      expectClean(compileOne('$iterate\n${ascribed('0', 'x')}'));
    });

    test('at a numeral it unfolds arm by arm', () {
      expectClean(compileOne('$iterate\n${ascribed('2', 'f(f(x))')}'));
    });

    test('at a successor it takes the second arm', () {
      expectClean(
        compileOne('$iterate\n${ascribed('n + 1', 'NatIterate(f, n, f(x))')}'),
      );
    });

    test('at a variable it does not unfold', () {
      final c = compileOne('$iterate\n${ascribed('n', 'x')}');
      expect(errorCodes(c), contains('PL3001'));
    });

    test('a wrong count is refused', () {
      final c = compileOne('$iterate\n${ascribed('1', 'x')}');
      expect(errorCodes(c), contains('PL3001'));
    });
  });

  group('matchReduct', () {
    const nat = IrConst(ConstRef.std('ℕ'));
    bool isNat(IrTerm t) => t == nat;
    IrNatLit lit(int n) => IrNatLit(BigInt.from(n), nat);
    // `match s: 0 ↦ 10; 1 ↦ 11; k + 2 ↦ k`.
    IrMatch over(IrTerm s) => IrMatch(
      [s],
      [
        IrMatchArm(const [], [lit(0)], lit(10)),
        IrMatchArm(const [], [lit(1)], lit(11)),
        IrMatchArm(
          [IrBinder('k', nat)],
          [IrBinary(IrBinaryOp.add, const IrBVar(0, 'k'), lit(2))],
          const IrBVar(0, 'k'),
        ),
      ],
      nat,
    );
    const t = IrFVar(7, 't');

    test('a numeral selects its arm', () {
      expect(matchReduct(over(lit(0)), isNat: isNat), lit(10));
      expect(matchReduct(over(lit(1)), isNat: isNat), lit(11));
      expect(matchReduct(over(lit(5)), isNat: isNat), lit(3));
    });

    test('`t + c` passes the arms it cannot be', () {
      // `t + 2` is neither 0 nor 1: the third arm, `k := t`.
      expect(
        matchReduct(over(IrBinary(IrBinaryOp.add, t, lit(2))), isNat: isNat),
        t,
      );
      // `(t + 1) + 2`: `k := t + 1`.
      expect(
        matchReduct(
          over(
            IrBinary(
              IrBinaryOp.add,
              IrBinary(IrBinaryOp.add, t, lit(1)),
              lit(2),
            ),
          ),
          isNat: isNat,
        ),
        IrBinary(IrBinaryOp.add, t, lit(1)),
      );
    });

    test('an arm it cannot decide stops it', () {
      // `t` may be 0; `t + 1` may be 1.
      expect(matchReduct(over(t), isNat: isNat), isNull);
      expect(
        matchReduct(over(IrBinary(IrBinaryOp.add, t, lit(1))), isNat: isNat),
        isNull,
      );
    });
  });

  test('the generated Lean checks each arm', () {
    final c = compileOne(iterate);
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    // The arms name the Lean constant, never the extern.
    expect(
      lean,
      contains(
        '(Nat.iterate op n a : α) = (match n with | 0 => a | k + 1 => '
        'Nat.iterate op k (op a)) :=\n'
        '  by split <;> rfl',
      ),
    );
    expect(lean, isNot(contains('NatIterate op')));
  });
}
