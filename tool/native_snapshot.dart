// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// Writes `lib/src/native/init_snapshot.plcert`: the `Init` declarations
/// `build --native` elaborates to and proves with (`snapshotRoots` below),
/// with everything they depend on, proofs included.
///
///     dart run tool/native_snapshot.dart <mathlib-workspace>
///
/// Runs `ProofLangCertify.lean` with Lean in [the workspace] (any Lake
/// project on the pinned toolchain). The snapshot needs no trust — the
/// kernel re-checks it on every native build — so a change here only
/// widens what native proofs may use. Regenerate on a toolchain bump, or
/// when the native prover needs a new `Init` lemma: add it below.
library;

import 'dart:io';

import 'package:path/path.dart' as p;

/// The roots, as the exporter's command line takes them.
const snapshotRoots = [
  // Logic and equality.
  'Eq.refl', 'Eq.symm', 'Eq.trans', 'Eq.mpr', 'Eq.mp', 'congrArg', 'congr', //
  'of_decide_eq_true', 'of_eq_true', 'True.intro', 'And.intro', 'Or.inl',
  'Or.inr', 'Iff.intro', 'Exists.intro', 'Ne', 'Not', 'absurd', 'trivial',
  // Natural numbers, their instances and decision procedures.
  'Decidable.decide', 'Nat.rec', 'Nat.succ', 'Nat.zero', 'Nat.decEq',
  'Nat.decLe', 'Nat.decLt', 'instDecidableEqNat', 'Nat.le', 'Nat.le.refl',
  'Nat.le.step', 'Nat.lt', 'instLENat', 'instLTNat', 'instDecidableAnd',
  'instDecidableOr', 'instDecidableNot', 'instDecidableIff',
  'instDecidableTrue', 'instDecidableFalse', 'HAdd.hAdd', 'HSub.hSub',
  'HMul.hMul', 'HDiv.hDiv', 'HMod.hMod', 'HPow.hPow', 'OfNat.ofNat',
  'LE.le', 'LT.lt', 'GE.ge', 'GT.gt', 'instHAdd', 'instAddNat', 'instHMul',
  'instMulNat', 'instHSub', 'instSubNat', 'instHPow', 'instPowNat',
  'instNatPowNat', 'instHDiv', 'Nat.instDiv', 'instHMod', 'Nat.instMod',
  'instOfNatNat',
  // Order lemmas, for linear combinations of hypotheses.
  'Nat.add_le_add', 'Nat.mul_le_mul_left', 'Nat.le_trans',
  'Nat.le_of_add_le_add_right', 'Nat.le_antisymm', 'Nat.le_of_eq',
  'Nat.add_right_cancel',
  // Linear arithmetic by reflection (`simp_arith`'s engine).
  'Nat.Internal.Linear.ExprCnstr.eq_true_of_isValid',
  'Nat.Internal.Linear.ExprCnstr.eq_false_of_isUnsat',
  'Nat.Internal.Linear.ExprCnstr.mk', 'Nat.Internal.Linear.Expr.num',
  'Nat.Internal.Linear.Expr.var', 'Nat.Internal.Linear.Expr.add',
  'Nat.Internal.Linear.Expr.mulL', 'Nat.Internal.Linear.Expr.mulR',
  'Lean.RArray.leaf', 'Lean.RArray.branch',
  // Divisibility over ℕ (`a ∣ b` is `∃ c, b = a * c`), and eliminating it.
  'Dvd.dvd', 'Nat.instDvd', 'Exists.elim', 'Nat.decidable_dvd',
  // Case analysis on a remainder: n = n % d + d * (n / d), n % d < d.
  'Nat.mod_add_div', 'Nat.mod_lt', 'Nat.le_add_left', 'Nat.not_lt_of_le',
  // Library lemmas the prover applies (native_prover.dart, _lemmas).
  'Nat.le_of_dvd', 'Nat.dvd_trans', 'Nat.dvd_add', 'Nat.dvd_mul_right',
  'Nat.dvd_mul_left', 'Nat.dvd_refl', 'Nat.pos_of_ne_zero',
  // Integers: the type, numerals, instances and decision procedures.
  'Int', 'Int.ofNat', 'Int.negSucc', 'instOfNat', 'Int.instAdd',
  'Int.instSub', 'Int.instMul', 'Int.instNegInt', 'Neg.neg', 'Int.instLEInt',
  'Int.instLTInt', 'Int.decEq', 'Int.decLe', 'Int.decLt', 'Iff.mp',
  // Integer order lemmas, for linear combinations of hypotheses.
  'Int.not_lt', 'Int.add_le_add', 'Int.le_of_add_le_add_right',
  'Int.le_trans', 'Int.le_refl', 'Int.le_of_eq', 'Int.le_antisymm',
  // Integer linear arithmetic by reflection (`grind`'s cutsat engine):
  // refute `p ≤ 0` for a normalised polynomial p.
  'Int.Internal.Linear.norm_le', 'Int.Internal.Linear.le_unsat',
  'Int.Internal.Linear.Expr.num', 'Int.Internal.Linear.Expr.var',
  'Int.Internal.Linear.Expr.add', 'Int.Internal.Linear.Expr.sub',
  'Int.Internal.Linear.Expr.neg', 'Int.Internal.Linear.Expr.mulL',
  'Int.Internal.Linear.Expr.mulR', 'Int.Internal.Linear.Poly.num',
  'Int.Internal.Linear.Poly.add', 'Int.Internal.Linear.Expr.norm',
  // Commutative-semiring normalisation by reflection (sums of monomials).
  'Nat.Internal.SOM.Expr.eq_of_toPoly_eq', 'Nat.Internal.SOM.Expr.num',
  'Nat.Internal.SOM.Expr.var', 'Nat.Internal.SOM.Expr.add',
  'Nat.Internal.SOM.Expr.mul',
];

Future<void> main(List<String> args) async {
  if (args.length != 1) {
    stderr.writeln('usage: dart run tool/native_snapshot.dart <workspace>');
    exitCode = 64;
    return;
  }
  // The repository root, from this script's own location (`tool/`), so
  // the tool works from any directory.
  final root = p.dirname(p.dirname(p.fromUri(Platform.script)));
  final out = p.join(root, 'lib', 'src', 'native', 'init_snapshot.plcert');
  final r = await Process.run('lake', [
    'env',
    'lean',
    '--run',
    p.join(root, 'lib', 'src', 'kernel', 'ProofLangCertify.lean'),
    out,
    'Init',
    '--',
    ...snapshotRoots,
  ], workingDirectory: args.single);
  stdout.write(r.stdout);
  stderr.write(r.stderr);
  exitCode = r.exitCode;
}
