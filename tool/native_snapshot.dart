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
  // What `by:` blocks run natively use (native_tactics.dart): its own
  // constants, and common `Init` lemmas the blocks cite.
  'Function.comp', 'Classical.byContradiction', 'False.elim', 'Iff.refl',
  'Classical.em', 'Or.elim', 'And.left', 'And.right', 'Iff.mpr',
  'Eq.subst', 'not_exists', 'not_or', 'not_and', 'Ne.symm',
  'Nat.add_comm', 'Nat.mul_comm', 'Nat.add_assoc', 'Nat.mul_assoc',
  'Nat.zero_add', 'Nat.add_zero', 'Nat.mul_one', 'Nat.one_mul',
  'Nat.mul_zero', 'Nat.zero_mul', 'Nat.left_distrib', 'Nat.right_distrib',
  'Nat.mul_add', 'Nat.add_mul', 'Nat.le_refl', 'Nat.succ_le_succ',
  'Nat.lt_irrefl', 'Nat.zero_lt_succ', 'Nat.succ_ne_zero', 'Nat.le_succ',
  // The tactics' rewriting and case splits, and the lemmas Euclid's
  // proofs cite.
  'propext', 'Eq.mp', 'Classical.byCases', 'Nat.not_succ_le_zero',
  'Nat.lt_or_gt_of_ne', 'funext',
  'Nat.strongRecOn', 'Classical.not_forall', 'Classical.not_imp',
  'Nat.zero_dvd', 'Nat.lt_or_eq_of_le', 'Nat.mul_pos', 'Nat.succ_pos',
  'Nat.le_of_not_lt', 'Nat.lt_of_not_le', 'Nat.dvd_add_right', 'Nat.dvd_refl',
  // Chaining a calculation (native_plans.dart, _transitivity).
  'Nat.lt_of_le_of_lt', 'Nat.lt_of_lt_of_le', 'Nat.lt_trans',
  'Int.le_trans', 'Int.lt_of_le_of_lt', 'Int.lt_of_lt_of_le', 'Int.lt_trans',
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
  // Commutative-ring normalisation over ℤ by reflection (`grind`'s ring
  // engine), and ℤ powers as Init elaborates them.
  'Lean.Grind.instCommRingInt', 'Lean.Grind.CommRing.toRing',
  'Lean.Grind.CommRing.Expr.num', 'Lean.Grind.CommRing.Expr.var',
  'Lean.Grind.CommRing.Expr.neg', 'Lean.Grind.CommRing.Expr.add',
  'Lean.Grind.CommRing.Expr.sub', 'Lean.Grind.CommRing.Expr.mul',
  'Lean.Grind.CommRing.Expr.pow', 'Lean.Grind.CommRing.Expr.denote',
  'Lean.Grind.CommRing.Expr.toPoly', 'Lean.Grind.CommRing.Poly.denote',
  'Lean.Grind.CommRing.Expr.denote_toPoly', 'Int.instNatPow',
  // Since 0.30.0: equal normal forms compared as a `Bool` (the kernel
  // evaluates `==`; comparing two `toPoly` calls by lazy unfolding
  // overflowed the stack on `a * k * m = a * (k * m)`).
  'Lean.Grind.CommRing.Expr.eq_of_toPoly_eq',
  // Since 0.30.0: Euclidean division and divisibility over ℤ, and the
  // lemmas relating `/` and `%` (the prover's atom facts, `by:` blocks).
  'Int.instDiv', 'Int.instMod', 'Int.instDvd', 'Int.mul_ediv_add_emod',
  'Int.emod_add_ediv_mul', 'Int.emod_nonneg', 'Int.emod_lt_of_pos',
  'Int.emod_two_eq', 'Int.ediv_emod_unique', 'Int.ne_of_lt', 'Int.ne_of_gt',
  'Int.lt_or_le',
  // Since 0.31.0: `x ^ (e + 1) = x ^ e * x` at ℤ, for an induction's `succ`
  // case (no definitional equality: `Int.pow` is `Nat.pow` on `|x|`).
  'Int.pow_succ',
  // Since 0.32.0: strong induction, ℕ combinations cancelling a common
  // factor, and truncated subtraction undone.
  'Nat.strongRecOn', 'Nat.le_of_mul_le_mul_left', 'Nat.sub_add_cancel',
  'Nat.lt_or_ge',
  // Since 0.33.0: ℕ division and remainder, as ℤ's since 0.30.0.
  'Nat.div_add_mod', 'Nat.div_lt_self', 'Nat.div_pos', 'Nat.le_of_not_lt',
  'Nat.mod_two_eq_zero_or_one',
  'Prod', 'Prod.mk', 'Prod.fst', 'Prod.snd',
  // Commutative-semiring normalisation by reflection (sums of monomials).
  'Nat.Internal.SOM.Expr.eq_of_toPoly_eq', 'Nat.Internal.SOM.Expr.num',
  'Nat.Internal.SOM.Expr.var', 'Nat.Internal.SOM.Expr.add',
  'Nat.Internal.SOM.Expr.mul',
];

/// The Mathlib roots of `mathlib_snapshot.plcert`, after [snapshotRoots]:
/// the constants the native elaborator writes ℝ and set terms with (as
/// Lean elaborates them: `Real.instAdd`, `Real.instLE`, numerals through
/// `instOfNatAtLeastTwo`, `Set.instMembership`, …), the `Set` lemmas `by:`
/// blocks cite, and the helper facts of `NativeReal.lean` the native
/// prover applies.
const mathlibSnapshotRoots = [
  // Sets: the type, membership, order (⊆), lattice (∪, ∩), builder.
  'Set', 'Set.instMembership', 'Membership.mem', 'Set.instLE', 'Set.instMax',
  'Set.instMin', 'Max.max', 'Min.min', 'Set.ofPred',
  // Set lemmas, applied by unification (no instance arguments).
  'EmptyCollection.emptyCollection', 'Set.instEmptyCollection',
  'Set.Subset.trans', 'Set.Subset.refl', 'Set.union_comm', 'Set.inter_comm',
  'Set.inter_subset_left', 'Set.inter_subset_right',
  'Set.subset_union_left', 'Set.subset_union_right', 'Set.ext',
  'Set.mem_setOf_eq',
  // ℝ functions.
  'Real.sqrt', 'Real.sqrt_nonneg',
  // Classes: the algebraic hierarchy, its parent projections (what the
  // instance resolver follows: native_instances.dart), and the lemmas
  // proofs over a class cite.
  'Group', 'CommGroup', 'Monoid', 'CommMonoid', 'AddGroup', 'AddCommGroup',
  'Ring', 'CommRing', 'Group.toDivInvMonoid', 'Group.toDivisionMonoid',
  'DivInvMonoid.toMonoid', 'DivInvMonoid.toInv', 'DivInvMonoid.toDiv',
  'Monoid.toMulOneClass', 'Monoid.toSemigroup', 'MulOneClass.toMul',
  'MulOneClass.toOne', 'Semigroup.toMul', 'DivisionMonoid.toInvolutiveInv',
  'InvolutiveInv.toInv', 'Monoid.toNPow', 'CommGroup.toGroup',
  'CommMonoid.toMonoid', 'inv_inv', 'mul_one', 'one_mul', 'mul_assoc',
  'mul_inv_cancel', 'inv_mul_cancel', 'mul_left_cancel', 'mul_right_cancel',
  'mul_comm', 'add_zero', 'zero_add', 'add_comm', 'add_assoc',
  // Primes (Euclid's `extern NatPrime = Nat.Prime`), factorials (`n!`),
  // and the lemmas Euclid's proofs cite.
  'Nat.Prime', 'Nat.prime_def', 'Nat.factorial', 'Nat.factorial_pos',
  'Nat.dvd_factorial', 'Nat.dvd_one', 'Nat.exists_prime_and_dvd',
  'Nat.exists_infinite_primes',
  // Finite sets (`Finset`, `range`, `card`, `filter`, images, products),
  // their membership and decidability, congruences, the totient, and the
  // lemmas Euler's proofs cite.
  'Finset', 'Finset.range', 'Finset.card', 'Finset.filter', 'Finset.image',
  'Finset.prod', 'Finset.instSetLike', 'SetLike.instMembership',
  'Nat.instCommMonoid', 'instDecidableEqNat', 'Nat.decLe', 'Nat.decLt',
  'instDecidableAnd', 'instDecidableOr', 'instDecidableNot',
  'Nat.instDecidableCoprime', 'Nat.Coprime', 'Nat.ModEq', 'Nat.totient',
  'Nat.gcd', 'Finset.mem_filter', 'Finset.mem_range', 'Finset.mem_image',
  'Nat.mod_lt', 'Nat.Coprime.mul_right', 'Nat.Coprime.symm', 'Nat.gcd_comm',
  'Nat.gcd_rec', 'Nat.ModEq.cancel_left_of_coprime',
  'Nat.ModEq.cancel_right_of_coprime', 'Nat.mod_eq_of_lt',
  'Finset.eq_of_subset_of_card_le', 'Finset.card_image_of_injOn',
  'Finset.prod_image', 'Nat.Coprime.prod_left', 'Finset.prod_const',
  'Finset.prod_mul_distrib', 'Finset.prod_nat_mod', 'Nat.totient_prime',
  'Nat.Prime.coprime_iff_not_dvd', 'Nat.ModEq.trans', 'Nat.ModEq.refl',
  'Nat.ModEq.symm', 'le_refl', 'Nat.le_refl', 'Finset.instPartialOrder',
  // `calc` over congruences: the `Trans` instances Lean's `calc` takes.
  'Trans.trans', 'instTransOfIsTrans', 'IsPreorder.toIsTrans',
  'IsEquiv.toIsPreorder', 'Nat.ModEq.instIsEquiv', 'instTransEq_1',
  'instTransEq', 'Nat.instTransLe', 'Nat.ModEq.pow_totient',
  // The type, its arithmetic, order and numerals.
  'Real', 'Real.instAdd', 'Real.instSub', 'Real.instMul', 'Real.instNeg',
  'Real.instLE', 'Real.instLT', 'Real.instZero', 'Real.instOne',
  'Real.instNatCast', 'Real.instMonoid', 'Real.instDivInvMonoid',
  'DivInvMonoid.toDiv', 'NPow.toPow', 'Monoid.toNPow', 'Zero.toOfNat0',
  'One.toOfNat1', 'instOfNatAtLeastTwo', 'Nat.instAtLeastTwoHAddOfNat',
  'Nat.instNeZeroSucc', 'Neg.neg',
  // The facts the prover applies (native_prover.dart, _lemmas).
  'ProofLang.Native.Real.sq_nonneg', 'ProofLang.Native.Real.mul_nonneg',
  'ProofLang.Native.Real.le_trans', 'ProofLang.Native.Real.le_refl',
  'ProofLang.Native.Real.add_nonneg',
  'ProofLang.Native.Real.mul_self_nonneg',
  'ProofLang.Native.Real.mul_pos', 'ProofLang.Native.Real.add_pos',
  'ProofLang.Native.Real.lt_trans', 'ProofLang.Native.Real.lt_of_lt_of_le',
  'ProofLang.Native.Real.lt_of_le_of_lt',
  // `ring` and `linarith` over ℝ (native_real.dart): the reflection
  // lemma, the certificates' helpers, and the constants the reifier
  // writes (`grind`'s ring `Expr`, ℝ's `Zero`).
  'ProofLang.Native.Real.ring_eq', 'ProofLang.Native.Real.le_of_not_lt\'',
  'ProofLang.Native.Real.lt_of_not_le\'', 'ProofLang.Native.Real.le_antisymm',
  'ProofLang.Native.Real.sub_nonneg_of_le',
  'ProofLang.Native.Real.sub_pos_of_lt',
  'ProofLang.Native.Real.sub_nonneg_of_eq',
  'ProofLang.Native.Real.sub_nonneg_of_eq\'',
  'ProofLang.Native.Real.le_of_not_lt', 'ProofLang.Native.Real.lt_of_not_le',
  'ProofLang.Native.Real.le_of_lt', 'ProofLang.Native.Real.nonneg_scale',
  'ProofLang.Native.Real.pos_scale', 'ProofLang.Native.Real.succ_pos',
  'ProofLang.Native.Real.pos_add_nonneg',
  'ProofLang.Native.Real.false_of_pos_eq_zero',
  'Lean.Grind.CommRing.Expr.natCast', 'Lean.Grind.CommRing.Expr.pow',
  'Lean.Grind.CommRing.Expr.neg', 'Lean.Grind.CommRing.Expr.sub',
  'Nat.cast', 'NatCast.natCast',
  // Limits (since 0.23.0): `|x|`, casts and `max` as Lean elaborates
  // them, the facts about atoms `linarith` adds, and Mathlib's lemmas at ℝ
  // (and `max` at ℕ) by Mathlib's names.
  'abs', 'Real.lattice', 'Real.instAddGroup', 'Int.cast', 'Real.instIntCast',
  'instNatCastInt', 'Max.max', 'Nat.instMax',
  'ProofLang.Native.Real.cast_nonneg', 'ProofLang.Native.Real.abs_nonneg\'',
  'ProofLang.Native.Real.le_abs_self\'', 'ProofLang.Native.Real.neg_abs_le\'',
  'ProofLang.Native.Real.mul_div_cancel_of_pos',
  'ProofLang.Native.Real.congr_real', 'ProofLang.Native.Real.sub_self',
  'ProofLang.Native.Real.sub_zero', 'ProofLang.Native.Real.sub_add_cancel',
  'ProofLang.Native.Real.abs_zero', 'ProofLang.Native.Real.abs_add_le',
  'ProofLang.Native.Real.abs_sub_le', 'ProofLang.Native.Real.abs_sub_comm',
  'ProofLang.Native.Real.abs_pos', 'ProofLang.Native.Real.abs_lt',
  'ProofLang.Native.Real.abs_of_pos', 'ProofLang.Native.Real.sub_ne_zero',
  'ProofLang.Native.Real.div_lt_iff₀', 'ProofLang.Native.Real.div_pos',
  'ProofLang.Native.Real.exists_nat_gt', 'ProofLang.Native.Real.Nat.cast_le',
  'ProofLang.Native.Real.le_max_left', 'ProofLang.Native.Real.le_max_right',
  'ProofLang.Native.Real.le_of_max_le_left',
  'ProofLang.Native.Real.le_of_max_le_right',
  // Structured steps (since 0.25.0): `obtain` eliminates an `∃`, `use`
  // introduces one; a bound on `|t|` split in two for `linarith`.
  'Exists.elim', 'Exists.intro', 'ProofLang.Native.Real.abs_lt_intro',
  'ProofLang.Native.Real.abs_le_intro',
  // Since 0.26.0: the order's two cases at ℝ, by Mathlib's name.
  'ProofLang.Native.Real.le_or_gt', 'Classical.byContradiction', 'Or.elim',
  'And.intro', 'Iff.intro',
  // Since 0.27.0: `min` at ℝ and `|·|` of a product.
  'Real.instMin', 'ProofLang.Native.Real.min_le_left',
  'ProofLang.Native.Real.min_le_right', 'ProofLang.Native.Real.lt_min',
  'ProofLang.Native.Real.abs_mul',
  // Since 0.29.0: quotients by a nonzero term, for `rw`, `field_simp` and
  // `ring` (`p / d` read as `p * d⁻¹`).
  'Real.instInv', 'ProofLang.Native.Real.zero_div',
  'ProofLang.Native.Real.div_self', 'ProofLang.Native.Real.div_eq_of_eq_mul\'',
  'ProofLang.Native.Real.eq_div_of_mul_eq\'',
  'ProofLang.Native.Real.div_eq_mul_inv\'', 'ProofLang.Native.Real.add_congr\'',
  'ProofLang.Native.Real.sub_congr\'', 'ProofLang.Native.Real.mul_congr\'',
  'ProofLang.Native.Real.neg_congr\'',
  'ProofLang.Native.Real.pow_congr\'',
  'ProofLang.Native.Real.eq_of_rewritten',
  // Since 0.31.0: casts ℕ → ℝ at the leaves, for `induction`'s `succ` case
  // and `push_cast`.
  'ProofLang.Native.Real.natCast_succ', 'ProofLang.Native.Real.natCast_add',
  'ProofLang.Native.Real.natCast_mul', 'ProofLang.Native.Real.natCast_zero',
  'ProofLang.Native.Real.natCast_one',
  'ProofLang.Native.Real.mul_le_mul_of_nonneg_right',
  // Since 0.32.0: `x ^ (n + 1)` rewritten by the native ring.
  'ProofLang.Native.Real.pow_succ',
  // Since 0.35.0, for tactic blocks: a quotient times its denominator, the
  // triangle inequality of a difference, and the other lemmas the
  // derivatives example's tactic proofs cite.
  'ProofLang.Native.Real.div_mul_cancel₀', 'ProofLang.Native.Real.one_pos',
  'ProofLang.Native.Real.abs_nonneg',
  'ProofLang.Native.Real.abs_sub_le\'',
  'ProofLang.Native.Real.mul_le_mul_of_nonneg_left',
  'ProofLang.Native.Real.mul_lt_mul_of_pos_left',
  'ProofLang.Native.Real.mul_lt_mul_of_pos_right',
  'ProofLang.Native.Real.mul_div_assoc\'',
  'ProofLang.Native.Real.mul_div_mul_left', 'ProofLang.Native.Real.mul_sub',
  // Since 0.36.0: the supremum (`extern … = sSup`) and the completeness
  // lemmas the completeness example's tactic proofs cite.
  'ProofLang.Native.Real.extern.sSup', 'ProofLang.Native.Real.le_csSup',
  'ProofLang.Native.Real.csSup_le',
  'ProofLang.Native.Real.exists_lt_of_lt_csSup',
  'ProofLang.Native.Real.sub_lt_self',
  // Since 0.41.0: the infimum, a sequence's supremum, and `√a`.
  'ProofLang.Native.Real.extern.sInf', 'ProofLang.Native.Real.extern.iSup',
  'ProofLang.Native.Real.csInf_le', 'ProofLang.Native.Real.le_csInf',
  'ProofLang.Native.Real.le_ciSup', 'ProofLang.Native.Real.ciSup_le',
  'ProofLang.Native.Real.sqrt_nonneg\'',
  'ProofLang.Native.Real.mul_self_sqrt\'',
  'BddBelow', 'lowerBounds', 'Set.range',
  // The `√` lemmas the completeness example's `√2` proof cites, by
  // Mathlib's names (ℝ's own, no instance arguments).
  'Real.sqrt_pos', 'Real.mul_self_sqrt',
  'ProofLang.Native.Real.lt_of_not_ge',
  // Since 0.42.0: the sequences example's tactic proofs.
  'ProofLang.Native.Real.exists_pow_lt_of_lt_one',
  'ProofLang.Native.Real.pow_le_pow_of_le_one',
  'ProofLang.Native.Real.pow_nonneg', 'ProofLang.Native.Real.abs_of_nonneg',
  'ProofLang.Native.Real.abs_div', 'ProofLang.Native.Real.abs_neg',
  'ProofLang.Native.Real.pow_zero', 'ProofLang.Native.Real.mul_add',
  'ProofLang.Native.Real.sub_eq_zero_of_eq\'',
  // Since 0.39.0: field identities (`_realFieldEq`).
  'ProofLang.Native.Real.field_mul_inv_sub',
  'ProofLang.Native.Real.field_term_zero',
  'ProofLang.Native.Real.field_term_zero_neg',
  'ProofLang.Native.Real.field_zero', 'ProofLang.Native.Real.field_one',
  'ProofLang.Native.Real.field_mul_ne_zero',
  'ProofLang.Native.Real.field_one_ne_zero',
  'ProofLang.Native.Real.field_pow_ne_zero',
  'ProofLang.Native.Real.field_cancel',
  'ProofLang.Native.Real.field_ne_of_pos',
  'ProofLang.Native.Real.field_ne_of_neg',
  // Since 0.43.0: inequalities with quotients (`_realClearedComparison`).
  'ProofLang.Native.Real.cleared_eq', 'ProofLang.Native.Real.cleared_lt_pos',
  'ProofLang.Native.Real.cleared_le_pos',
  'ProofLang.Native.Real.cleared_lt_neg',
  'ProofLang.Native.Real.cleared_le_neg',
  'ProofLang.Native.Real.sign_mul_pos_pos',
  'ProofLang.Native.Real.sign_mul_pos_neg',
  'ProofLang.Native.Real.sign_mul_neg_pos',
  'ProofLang.Native.Real.sign_mul_neg_neg', 'ProofLang.Native.Real.sign_one',
  'ProofLang.Native.Real.real_nat',
  'ProofLang.Native.Real.cleared_transport_lt',
  'ProofLang.Native.Real.cleared_transport_le',
  // Since 0.44.0: `push_neg`'s rules (`_pushNegRules`).
  'ProofLang.Native.Real.not_le_iff', 'ProofLang.Native.Real.not_lt_iff',
  'ProofLang.Native.Real.not_ge_iff', 'ProofLang.Native.Real.not_gt_iff',
  'ProofLang.Native.Real.nat_not_ge', 'ProofLang.Native.Real.nat_not_gt',
  'ProofLang.Native.Real.not_ne_iff',
  'Nat.not_le', 'Nat.not_lt', 'Classical.not_not',
  // Rewriting under a binder by congruence (`_rewriteUnderBinder`).
  'forall_congr',
  // Since 0.45.0: an index below `n + 1` is below `n` or is `n`.
  'Nat.lt_succ_iff_lt_or_eq',
  'ProofLang.Native.Real.atReal.le_max_left',
  'ProofLang.Native.Real.atReal.le_max_right',
  // Since 0.46.0: casts compared as the naturals; finite sums at ℝ.
  'ProofLang.Native.Real.cast_le_of_le',
  'ProofLang.Native.Real.cast_lt_of_lt',
  'ProofLang.Native.Real.Finset.sum_range_succ',
  'ProofLang.Native.Real.Finset.sum_range_zero',
  'ProofLang.Native.Real.Finset.sum_le_sum',
  'ProofLang.Native.Real.Finset.sum_nonneg',
  'BddAbove', 'Set.Nonempty', 'upperBounds',
];

/// Writes `init_snapshot.plcert` (from `Init`), or with `--mathlib`
/// `mathlib_snapshot.plcert.gz` (from `NativeReal.lean`, which imports
/// Mathlib: the workspace must have it).
Future<void> main(List<String> args) async {
  final mathlib = args.contains('--mathlib');
  final rest = [
    for (final a in args)
      if (a != '--mathlib') a,
  ];
  if (rest.length != 1) {
    stderr.writeln(
      'usage: dart run tool/native_snapshot.dart [--mathlib] <workspace>',
    );
    exitCode = 64;
    return;
  }
  // The repository root, from this script's own location (`tool/`), so
  // the tool works from any directory.
  final root = p.dirname(p.dirname(p.fromUri(Platform.script)));
  final native = p.join(root, 'lib', 'src', 'native');
  // The Mathlib snapshot is gzipped below (11000 declarations, about 20 MB
  // of text).
  final out = p.join(
    native,
    mathlib ? 'mathlib_snapshot.plcert' : 'init_snapshot.plcert',
  );
  final r = await Process.run('lake', [
    'env',
    'lean',
    '--run',
    p.join(root, 'lib', 'src', 'kernel', 'ProofLangCertify.lean'),
    out,
    mathlib ? p.join(native, 'NativeReal.lean') : 'Init',
    '--',
    ...snapshotRoots,
    if (mathlib) ...mathlibSnapshotRoots,
  ], workingDirectory: rest.single);
  stdout.write(r.stdout);
  stderr.write(r.stderr);
  exitCode = r.exitCode;
  if (mathlib && r.exitCode == 0) {
    // Shipped gzipped, as `loadMathlibSnapshot` reads it.
    final plain = File(out);
    File('$out.gz').writeAsBytesSync(gzip.encode(plain.readAsBytesSync()));
    plain.deleteSync();
  }
}
