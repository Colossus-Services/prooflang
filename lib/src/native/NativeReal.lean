/-
Copyright © 2026 Graciliano M. P. All rights reserved.
This code is governed by the Apache License, Version 2.0.
Please refer to the LICENSE and AUTHORS files for details.

The ℝ facts `build --native` proves with, as theorems Lean elaborates once,
when `tool/native_snapshot.dart --mathlib` writes
`mathlib_snapshot.plcert.gz`. Its imports also bring the sets and `sqrt`
that snapshot carries.

Each one is a Mathlib lemma instantiated at ℝ. Lean's instance search
fills in the lemma's many class arguments (`Semiring ℝ`, `PosMulMono ℝ`,
…) here, so the native prover can apply the fact by first-order matching
against goals stated with ℝ's own instances (`Real.instLE`, `Real.instMul`,
…), the way the native elaborator writes them.

Nothing here is trusted: the snapshot carries the proofs, and ProofLang's
kernel re-checks them on every native build. They are theorems, so they
add no meaning to a statement: offline verification needs no pins for
them.
-/
-- The path the code generator imports ℝ by (`Prelude.real`); the old
-- `Mathlib.Data.Real.Basic` is deprecated in Mathlib v4.36.0.
import Mathlib.Basic.Real.Basic
-- Sets and `Real.sqrt`, as `Prelude.set` and `sqrt` import them.
import Mathlib.Data.Set.Basic
import Mathlib.Analysis.Real.Sqrt
-- ℝ's supremum (`sSup`, a conditionally complete order), for projects
-- naming it (`extern Sup = sSup`, since 0.36.0).
import Mathlib.Algebra.Order.Archimedean.Real.Basic
-- `Nat.Prime`, for projects naming it (`extern NatPrime = Nat.Prime`),
-- with factorials and the infinitude of primes.
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Factorial.Basic
-- Finite sets, their products, congruences and the totient, as Euler's
-- proof imports them.
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.FieldTheory.Finite.Basic
-- `exists_nat_gt` at ℝ (its `Archimedean` instance), for the limits
-- example.
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace ProofLang.Native.Real

theorem sq_nonneg (x : ℝ) : 0 ≤ x ^ 2 := _root_.sq_nonneg x

theorem mul_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y :=
  _root_.mul_nonneg hx hy

theorem le_trans {x y z : ℝ} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z :=
  _root_.le_trans h1 h2

theorem le_refl (x : ℝ) : x ≤ x := _root_.le_refl x

theorem add_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y :=
  _root_.add_nonneg hx hy

theorem mul_self_nonneg (x : ℝ) : 0 ≤ x * x := _root_.mul_self_nonneg x

theorem mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y :=
  _root_.mul_pos hx hy

theorem add_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < x + y :=
  _root_.add_pos hx hy

theorem lt_trans {x y z : ℝ} (h1 : x < y) (h2 : y < z) : x < z :=
  _root_.lt_trans h1 h2

theorem lt_of_lt_of_le {x y z : ℝ} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  _root_.lt_of_lt_of_le h1 h2

theorem lt_of_le_of_lt {x y z : ℝ} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  _root_.lt_of_le_of_lt h1 h2

/-! ## Ring normalisation (`ring`), by reflection

`grind`'s commutative-ring normaliser (`Lean.Grind.CommRing`, in `Init`),
over ℝ through Mathlib's `CommRing.toGrindCommRing`. The native prover
reifies both sides of an equation into `Expr`s; the kernel evaluates their
normal forms (`toPoly`) for `h` (by `rfl`) and unfolds their denotations to
the goal's sides. -/

-- `h` is a `Bool` equation (`==`, by `rfl` on `true`): the kernel checks
-- it by evaluating both normal forms. A `Prop` equation `a.toPoly =
-- b.toPoly` would have it compare two unevaluated `toPoly` calls by lazy
-- unfolding, which recursed past the stack on `x + y - a = x - a + y`.
open Lean.Grind.CommRing in
theorem ring_eq (ctx : Context ℝ) (a b : Expr) (h : a.toPoly == b.toPoly) :
    a.denote ctx = b.denote ctx :=
  Expr.eq_of_toPoly_eq ctx a b h

/-! ## Linear arithmetic (`linarith`), by certificates

The native prover proves a comparison by contradiction, the way Mathlib's
`linarith` does: the goal's negation joins the hypotheses, each a fact
`0 ≤ p` or `0 < p`; a Farkas certificate (found in Dart, by an exact
simplex) gives natural coefficients `nᵢ` with `∑ nᵢ pᵢ + n₀ = 0` as a ring
identity and a strict term among them, so `0 < 0`. -/

/-- The goals, by contradiction. -/
theorem le_of_not_lt' {a b : ℝ} (h : b < a → False) : a ≤ b := le_of_not_gt h

theorem lt_of_not_le' {a b : ℝ} (h : b ≤ a → False) : a < b := lt_of_not_ge h

theorem le_antisymm {a b : ℝ} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  _root_.le_antisymm h1 h2

/-- The hypotheses, as facts `0 ≤ p` or `0 < p`. -/
theorem sub_nonneg_of_le {a b : ℝ} (h : a ≤ b) : 0 ≤ b - a := sub_nonneg.mpr h

theorem sub_pos_of_lt {a b : ℝ} (h : a < b) : 0 < b - a := sub_pos.mpr h

theorem sub_nonneg_of_eq {a b : ℝ} (h : a = b) : 0 ≤ b - a :=
  sub_nonneg.mpr h.le

theorem sub_nonneg_of_eq' {a b : ℝ} (h : a = b) : 0 ≤ a - b :=
  sub_nonneg.mpr h.ge

theorem le_of_not_lt {a b : ℝ} (h : ¬a < b) : b ≤ a := not_lt.mp h

theorem lt_of_not_le {a b : ℝ} (h : ¬a ≤ b) : b < a := not_le.mp h

theorem le_of_lt {a b : ℝ} (h : a < b) : a ≤ b := h.le

/-- The certificate's terms: a fact scaled by its coefficient, and the
constant. A strict fact's coefficient is written `n + 1`, positive. -/
theorem nonneg_scale (n : ℕ) {p : ℝ} (h : 0 ≤ p) : 0 ≤ (n : ℝ) * p :=
  _root_.mul_nonneg (Nat.cast_nonneg n) h

theorem pos_scale (n : ℕ) {p : ℝ} (h : 0 < p) : 0 < ((n : ℝ) + 1) * p :=
  _root_.mul_pos (Nat.cast_add_one_pos n) h

theorem succ_pos (n : ℕ) : 0 < (n : ℝ) + 1 := Nat.cast_add_one_pos n

/-- The terms summed, strict ones first (so `add_pos` for those). -/
theorem pos_add_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) : 0 < p + q :=
  add_pos_of_pos_of_nonneg hp hq

/-- The contradiction: a positive sum that is, as a ring identity, zero. -/
theorem false_of_pos_eq_zero {q : ℝ} (hq : 0 < q) (h : q = 0) : False :=
  hq.ne' h

/-! ## Facts about atoms (since 0.23.0)

What `linarith` knows of an atom it cannot see into: a cast is
nonnegative, `|t|` bounds `t` and `-t`, and `x / d` times `d` is `x` when
`d` is positive (a numeral, say). The native prover adds these for the atoms
of its problem. -/

theorem cast_nonneg (n : ℕ) : 0 ≤ (n : ℝ) := Nat.cast_nonneg n

theorem abs_nonneg' (t : ℝ) : 0 ≤ |t| := abs_nonneg t

theorem le_abs_self' (t : ℝ) : t ≤ |t| := le_abs_self t

theorem neg_abs_le' (t : ℝ) : -t ≤ |t| := by
  have := neg_le_abs t
  linarith

theorem mul_div_cancel_of_pos (x : ℝ) {d : ℝ} (h : 0 < d) : d * (x / d) = x :=
  mul_div_cancel₀ x h.ne'

/-- A bound on `|t|` from bounds on `t` (since 0.25.0): `linarith`'s goal
`|t| < e` split in two, each by linear arithmetic. -/
theorem abs_lt_intro {t e : ℝ} (h1 : -e < t) (h2 : t < e) : |t| < e :=
  _root_.abs_lt.mpr ⟨h1, h2⟩

theorem abs_le_intro {t e : ℝ} (h1 : -e ≤ t) (h2 : t ≤ e) : |t| ≤ e :=
  _root_.abs_le.mpr ⟨h1, h2⟩

/-- Congruence for one argument, at ℝ: a ring identity under a function
(`|A| = |B|` from `A = B`). -/
theorem congr_real (f : ℝ → ℝ) {a b : ℝ} (h : a = b) : f a = f b := congrArg f h

/-! ## Mathlib's lemmas at ℝ (and `max` at ℕ), by Mathlib's names

The native tactics resolve a name to its Mathlib lemma first and, failing
that (its instance arguments need instance search), to the one here: the
limits example's proofs cite these. -/

theorem sub_self (a : ℝ) : a - a = 0 := _root_.sub_self a

theorem sub_zero (a : ℝ) : a - 0 = a := _root_.sub_zero a

theorem sub_add_cancel (a b : ℝ) : a - b + b = a := _root_.sub_add_cancel a b

theorem abs_zero : |(0 : ℝ)| = 0 := _root_.abs_zero

theorem abs_add_le (a b : ℝ) : |a + b| ≤ |a| + |b| := _root_.abs_add_le a b

theorem abs_sub_le (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| :=
  _root_.abs_sub_le a b c

theorem abs_sub_comm (a b : ℝ) : |a - b| = |b - a| := _root_.abs_sub_comm a b

theorem abs_pos {a : ℝ} : 0 < |a| ↔ a ≠ 0 := _root_.abs_pos

theorem abs_lt {a b : ℝ} : |a| < b ↔ -b < a ∧ a < b := _root_.abs_lt

theorem abs_of_pos {a : ℝ} (h : 0 < a) : |a| = a := _root_.abs_of_pos h

theorem sub_ne_zero {a b : ℝ} : a - b ≠ 0 ↔ a ≠ b := _root_.sub_ne_zero

theorem div_lt_iff₀ {a b c : ℝ} (hc : 0 < c) : a / c < b ↔ a < b * c :=
  _root_.div_lt_iff₀ hc

theorem div_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  _root_.div_pos ha hb

theorem exists_nat_gt (x : ℝ) : ∃ n : ℕ, x < n := _root_.exists_nat_gt x

theorem Nat.cast_le {m n : ℕ} : (m : ℝ) ≤ n ↔ m ≤ n := _root_.Nat.cast_le

theorem le_or_gt (a b : ℝ) : a ≤ b ∨ b < a := _root_.le_or_gt a b

-- Since 0.27.0, for the continuity example: `min` at ℝ (a common `δ`),
-- and `|·|` of a product (also a fact `linarith` adds about its atoms).
theorem min_le_left (a b : ℝ) : min a b ≤ a := _root_.min_le_left a b

theorem min_le_right (a b : ℝ) : min a b ≤ b := _root_.min_le_right a b

theorem lt_min {a b c : ℝ} (h₁ : a < b) (h₂ : a < c) : a < min b c :=
  _root_.lt_min h₁ h₂

theorem abs_mul (a b : ℝ) : |a * b| = |a| * |b| := _root_.abs_mul a b

theorem le_max_left (a b : ℕ) : a ≤ max a b := _root_.le_max_left a b

theorem le_max_right (a b : ℕ) : b ≤ max a b := _root_.le_max_right a b

theorem le_of_max_le_left {a b c : ℕ} (h : max a b ≤ c) : a ≤ c :=
  _root_.le_of_max_le_left h

theorem le_of_max_le_right {a b c : ℕ} (h : max a b ≤ c) : b ≤ c :=
  _root_.le_of_max_le_right h

-- Since 0.29.0, for the derivatives example: quotients by a nonzero term.
theorem zero_div (a : ℝ) : 0 / a = 0 := _root_.zero_div a

theorem div_self {a : ℝ} (h : a ≠ 0) : a / a = 1 := _root_.div_self h

-- Since 0.35.0, for the derivatives example: a quotient times its nonzero
-- denominator (`f x − f a` as the difference quotient times `x − a`), and
-- the triangle inequality of a difference (`abs_add_le`, above, of a sum),
-- both for tactic blocks only. `linarith`'s own atom facts are other
-- helpers (`mul_div_cancel_of_pos`, `abs_add_le`), and it splits no
-- `|p − q|`.
theorem div_mul_cancel₀ (a : ℝ) {b : ℝ} (h : b ≠ 0) : a / b * b = a :=
  _root_.div_mul_cancel₀ a h

theorem one_pos : (0 : ℝ) < 1 := _root_.one_pos

-- By Mathlib's name, for tactic blocks (`abs_nonneg'` is the atom fact).
theorem abs_nonneg (a : ℝ) : 0 ≤ |a| := _root_.abs_nonneg a

theorem abs_sub_le' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have h := _root_.abs_add_le a (-b)
  rwa [← sub_eq_add_neg, abs_neg] at h

/-! ## Quotients for `field_simp` and `ring` (since 0.29.0)

Not Mathlib's names: what the native `field_simp` and `ring` build. -/

/-- `field_simp` on a goal `n / d = r`: it becomes `n = r * d`. -/
theorem div_eq_of_eq_mul' {n d r : ℝ} (hd : d ≠ 0) (h : n = r * d) :
    n / d = r := (div_eq_iff hd).mpr h

/-- `field_simp` on a goal `r = n / d`: it becomes `r * d = n`. -/
theorem eq_div_of_mul_eq' {n d r : ℝ} (hd : d ≠ 0) (h : r * d = n) :
    r = n / d := (eq_div_iff hd).mpr h

/-- `ring` reads `p / d` as `p * d⁻¹` (not definitionally equal at ℝ). -/
theorem div_eq_mul_inv' (p d : ℝ) : p / d = p * d⁻¹ := div_eq_mul_inv p d

/-- The congruences that carry [div_eq_mul_inv'] through a ring term. -/
theorem add_congr' {a a' b b' : ℝ} (ha : a = a') (hb : b = b') :
    a + b = a' + b' := ha ▸ hb ▸ rfl

theorem sub_congr' {a a' b b' : ℝ} (ha : a = a') (hb : b = b') :
    a - b = a' - b' := ha ▸ hb ▸ rfl

theorem mul_congr' {a a' b b' : ℝ} (ha : a = a') (hb : b = b') :
    a * b = a' * b' := ha ▸ hb ▸ rfl

theorem neg_congr' {a a' : ℝ} (ha : a = a') : -a = -a' := ha ▸ rfl
theorem pow_congr' {a a' : ℝ} (n : ℕ) (ha : a = a') : a ^ n = a' ^ n :=
  ha ▸ rfl

/-- `a = b` from the ring identity `a' = b'` of their rewritten forms. -/
theorem eq_of_rewritten {a a' b b' : ℝ} (ha : a = a') (hb : b = b')
    (h : a' = b') : a = b := ha ▸ hb ▸ h

/-! ## Casts ℕ → ℝ at the leaves (since 0.31.0)

Not definitional equalities at ℝ: what an `induction` step's `succ` case
(`↑(k + 1)` as `↑k + 1`) and the native `push_cast` rewrite with. -/

theorem natCast_succ (n : ℕ) : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 :=
  Nat.cast_succ n

theorem natCast_add (m n : ℕ) : ((m + n : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) :=
  Nat.cast_add m n

theorem natCast_mul (m n : ℕ) : ((m * n : ℕ) : ℝ) = (m : ℝ) * (n : ℝ) :=
  Nat.cast_mul m n

theorem natCast_zero : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero

theorem natCast_one : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one

-- Since 0.32.0: `x ^ (n + 1) = x ^ n * x`, which the native ring rewrites
-- by (at ℝ, powers are no recursion on the exponent).
theorem pow_succ (a : ℝ) (n : ℕ) : a ^ (n + 1) = a ^ n * a := _root_.pow_succ a n

-- Since 0.31.0, for the sums example (Bernoulli's inequality): a bound
-- multiplied by a nonnegative factor, by Mathlib's name.
theorem mul_le_mul_of_nonneg_right {a b c : ℝ} (h : b ≤ c) (hc : 0 ≤ a) :
    b * a ≤ c * a := _root_.mul_le_mul_of_nonneg_right h hc

-- Since 0.35.0, for the derivatives example (the product and chain
-- rules): bounds multiplied by a factor, on either side, by Mathlib's
-- names.
theorem mul_le_mul_of_nonneg_left {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) :
    a * b ≤ a * c := _root_.mul_le_mul_of_nonneg_left h ha

theorem mul_lt_mul_of_pos_left {a b c : ℝ} (h : b < c) (ha : 0 < a) :
    a * b < a * c := _root_.mul_lt_mul_of_pos_left h ha

theorem mul_lt_mul_of_pos_right {a b c : ℝ} (h : b < c) (ha : 0 < a) :
    b * a < c * a := _root_.mul_lt_mul_of_pos_right h ha

-- The chain rule's quotient, `m · (N / (m · (x − a))) = N / (x − a)`, by
-- rewriting, and a common factor taken out.
theorem mul_div_assoc' (a b c : ℝ) : a * (b / c) = a * b / c :=
  _root_.mul_div_assoc' a b c

theorem mul_div_mul_left (a b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    c * a / (c * b) = a / b := _root_.mul_div_mul_left a b hc

theorem mul_sub (a b c : ℝ) : a * (b - c) = a * b - a * c := _root_.mul_sub a b c

-- Since 0.36.0, the completeness of ℝ: the supremum bounds a bounded set,
-- is below every bound of a nonempty one, and has elements just below it.
-- Mathlib's statements at ℝ, for the completeness example's tactic blocks.
theorem le_csSup {s : Set ℝ} {a : ℝ} (h₁ : BddAbove s) (h₂ : a ∈ s) :
    a ≤ sSup s := _root_.le_csSup h₁ h₂

theorem csSup_le {s : Set ℝ} {a : ℝ} (h₁ : s.Nonempty) (h₂ : ∀ b ∈ s, b ≤ a) :
    sSup s ≤ a := _root_.csSup_le h₁ h₂

theorem exists_lt_of_lt_csSup {s : Set ℝ} {b : ℝ} (hs : s.Nonempty)
    (hb : b < sSup s) : ∃ a ∈ s, b < a := _root_.exists_lt_of_lt_csSup hs hb

theorem sub_lt_self (a : ℝ) {b : ℝ} (h : 0 < b) : a - b < a := _root_.sub_lt_self a h

-- Since 0.39.0, field identities (`_realFieldEq`): an equation with
-- quotients holds when, times the product `D` of its nonzero denominators,
-- it is a ring identity up to `d · d⁻¹ - 1 = 0` for each denominator `d`.
theorem field_mul_inv_sub (d : ℝ) (h : d ≠ 0) : d * d⁻¹ - 1 = 0 := by
  rw [_root_.mul_inv_cancel₀ h]; ring

theorem field_term_zero (n : ℕ) (c e s : ℝ) (he : e = 0) (hs : s = 0) :
    (n : ℝ) * c * e + s = 0 := by
  rw [he, hs]; ring

theorem field_term_zero_neg (n : ℕ) (c e s : ℝ) (he : e = 0) (hs : s = 0) :
    -((n : ℝ) * c) * e + s = 0 := by
  rw [he, hs]; ring

theorem field_zero : (0 : ℝ) = 0 := rfl

theorem field_one : (1 : ℝ) = 1 := rfl

theorem field_mul_ne_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 :=
  _root_.mul_ne_zero ha hb

theorem field_one_ne_zero : (1 : ℝ) ≠ 0 := _root_.one_ne_zero

theorem field_pow_ne_zero (a : ℝ) (n : ℕ) (h : a ≠ 0) : a ^ n ≠ 0 :=
  _root_.pow_ne_zero n h

theorem field_cancel (D a b s : ℝ) (hD : D ≠ 0) (h : D * a = D * b + s)
    (hs : s = 0) : a = b := by
  rw [hs, add_zero] at h; exact _root_.mul_left_cancel₀ hD h

theorem field_ne_of_pos {d : ℝ} (h : 0 < d) : d ≠ 0 := _root_.ne_of_gt h

theorem field_ne_of_neg {d : ℝ} (h : d < 0) : d ≠ 0 := _root_.ne_of_lt h

-- Since 0.43.0, inequalities with quotients (`_realClearedComparison`):
-- `a < b` from `D · a − D · b = Q` (`D` the denominators' product, of known
-- sign) and the sign of `Q`, quotient-free.
theorem cleared_eq (L R Q T : ℝ) (h : L - R = Q + T) (ht : T = 0) :
    L - R = Q := by
  rw [ht, add_zero] at h; exact h

theorem cleared_lt_pos {D a b Q : ℝ} (hD : 0 < D) (h : D * a - D * b = Q)
    (hq : Q < 0) : a < b := by
  by_contra hc
  have : 0 ≤ D * (a - b) := mul_nonneg hD.le (by linarith)
  rw [mul_sub] at this
  linarith

theorem cleared_le_pos {D a b Q : ℝ} (hD : 0 < D) (h : D * a - D * b = Q)
    (hq : Q ≤ 0) : a ≤ b := by
  by_contra hc
  have : 0 < D * (a - b) := mul_pos hD (by linarith)
  rw [mul_sub] at this
  linarith

theorem cleared_lt_neg {D a b Q : ℝ} (hD : D < 0) (h : D * a - D * b = Q)
    (hq : 0 < Q) : a < b := by
  by_contra hc
  have : D * (a - b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD.le (by linarith)
  rw [mul_sub] at this
  linarith

theorem cleared_le_neg {D a b Q : ℝ} (hD : D < 0) (h : D * a - D * b = Q)
    (hq : 0 ≤ Q) : a ≤ b := by
  by_contra hc
  have : D * (a - b) < 0 := mul_neg_of_neg_of_pos hD (by linarith)
  rw [mul_sub] at this
  linarith

theorem sign_mul_pos_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  _root_.mul_pos ha hb

theorem sign_mul_pos_neg {a b : ℝ} (ha : 0 < a) (hb : b < 0) : a * b < 0 :=
  _root_.mul_neg_of_pos_of_neg ha hb

theorem sign_mul_neg_pos {a b : ℝ} (ha : a < 0) (hb : 0 < b) : a * b < 0 :=
  _root_.mul_neg_of_neg_of_pos ha hb

theorem sign_mul_neg_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) : 0 < a * b :=
  _root_.mul_pos_of_neg_of_neg ha hb

theorem sign_one : (0 : ℝ) < 1 := _root_.one_pos

theorem real_nat (n : ℕ) : (n : ℝ) = (n : ℝ) := rfl

-- Since 0.44.0, `push_neg`'s comparisons at ℝ (the generic `not_le` needs
-- an instance search the native tactics do not have).
theorem not_le_iff {a b : ℝ} : ¬a ≤ b ↔ b < a := _root_.not_le

theorem not_lt_iff {a b : ℝ} : ¬a < b ↔ b ≤ a := _root_.not_lt

-- `≥` and `>` stated as such: `push_neg`'s rules match syntactically.
theorem not_ge_iff {a b : ℝ} : ¬a ≥ b ↔ a < b := _root_.not_le

theorem not_gt_iff {a b : ℝ} : ¬a > b ↔ a ≤ b := _root_.not_lt

theorem nat_not_ge {a b : ℕ} : ¬a ≥ b ↔ a < b := Nat.not_le

theorem nat_not_gt {a b : ℕ} : ¬a > b ↔ a ≤ b := Nat.not_lt

theorem not_ne_iff {α : Sort*} {a b : α} : ¬a ≠ b ↔ a = b := Classical.not_not

-- Since 0.45.0, Mathlib's lemmas at ℝ whose names the ℕ ones above
-- already take (`le_max_left` is at ℕ here): a namespace of their own,
-- which the native tactics also search (`_constants`).
namespace atReal

theorem le_max_left (a b : ℝ) : a ≤ max a b := _root_.le_max_left a b

theorem le_max_right (a b : ℝ) : b ≤ max a b := _root_.le_max_right a b

end atReal

-- Since 0.46.0, casts compared as the naturals are (`exact_mod_cast`).
theorem cast_le_of_le {a b : ℕ} (h : a ≤ b) : (a : ℝ) ≤ b := Nat.cast_le.mpr h

theorem cast_lt_of_lt {a b : ℕ} (h : a < b) : (a : ℝ) < b := Nat.cast_lt.mpr h

-- Since 0.46.0, finite sums at ℝ under Mathlib's names: `rw
-- [Finset.sum_range_succ]` finds them as `ProofLang.Native.Real.Finset.…`
-- (the native tactics have no instance search for the generic ones).
namespace Finset

theorem sum_range_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ x ∈ _root_.Finset.range (n + 1), f x =
      ∑ x ∈ _root_.Finset.range n, f x + f n :=
  _root_.Finset.sum_range_succ f n

theorem sum_range_zero (f : ℕ → ℝ) : ∑ x ∈ _root_.Finset.range 0, f x = 0 :=
  _root_.Finset.sum_range_zero f

theorem sum_le_sum {s : _root_.Finset ℕ} {f g : ℕ → ℝ}
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i :=
  _root_.Finset.sum_le_sum h

theorem sum_nonneg {s : _root_.Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i :=
  _root_.Finset.sum_nonneg h

end Finset

theorem cleared_transport_lt {a a₂ b b₂ : ℝ} (ha : a = a₂) (hb : b = b₂)
    (h : a₂ < b₂) : a < b := by
  rw [ha, hb]; exact h

theorem cleared_transport_le {a a₂ b b₂ : ℝ} (ha : a = a₂) (hb : b = b₂)
    (h : a₂ ≤ b₂) : a ≤ b := by
  rw [ha, hb]; exact h

-- `sSup` at ℝ, as Lean elaborates `sSup S` for `S : Set ℝ`: what an
-- `extern … = sSup` compiles to natively (its type and instance are
-- implicit, which the native elaborator does not search for; and `sSup` is
-- `SupSet.sSup`, exported).
noncomputable def extern.sSup : Set ℝ → ℝ := @SupSet.sSup ℝ _

-- Since 0.41.0: the infimum and the supremum of a sequence, as `sSup`
-- above (`extern … = sInf`, `extern … = iSup`), with their facts at ℝ; and
-- `√a`'s, for `linarith` (`_atomFacts`).
noncomputable def extern.sInf : Set ℝ → ℝ := @InfSet.sInf ℝ _

noncomputable def extern.iSup : (ℕ → ℝ) → ℝ := @_root_.iSup ℝ ℕ _

theorem csInf_le {s : Set ℝ} {a : ℝ} (h₁ : BddBelow s) (h₂ : a ∈ s) :
    sInf s ≤ a := _root_.csInf_le h₁ h₂

theorem le_csInf {s : Set ℝ} {a : ℝ} (h₁ : s.Nonempty) (h₂ : ∀ b ∈ s, a ≤ b) :
    a ≤ sInf s := _root_.le_csInf h₁ h₂

theorem le_ciSup {f : ℕ → ℝ} (h : BddAbove (Set.range f)) (c : ℕ) :
    f c ≤ iSup f := _root_.le_ciSup h c

theorem ciSup_le {f : ℕ → ℝ} {a : ℝ} (h : ∀ n, f n ≤ a) : iSup f ≤ a :=
  _root_.ciSup_le h

theorem sqrt_nonneg' (a : ℝ) : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a

-- Since 0.42.0, for the sequences example's tactic proofs: powers of a
-- real below 1, absolute values of quotients and negations, and the ring
-- rewrites its induction uses.
theorem exists_pow_lt_of_lt_one {x y : ℝ} (hx : 0 < x) (hy : y < 1) :
    ∃ n : ℕ, y ^ n < x := _root_.exists_pow_lt_of_lt_one hx hy

theorem pow_le_pow_of_le_one {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) {m n : ℕ}
    (h : m ≤ n) : a ^ n ≤ a ^ m := _root_.pow_le_pow_of_le_one h₀ h₁ h

theorem pow_nonneg {a : ℝ} (h : 0 ≤ a) (n : ℕ) : 0 ≤ a ^ n :=
  _root_.pow_nonneg h n

theorem abs_of_nonneg {a : ℝ} (h : 0 ≤ a) : |a| = a := _root_.abs_of_nonneg h

theorem abs_div (a b : ℝ) : |a / b| = |a| / |b| := _root_.abs_div a b

theorem abs_neg (a : ℝ) : |-a| = |a| := _root_.abs_neg a

theorem pow_zero (a : ℝ) : a ^ 0 = 1 := _root_.pow_zero a

theorem mul_add (a b c : ℝ) : a * (b + c) = a * b + a * c := _root_.mul_add a b c

-- An equation's difference, for `_realRingByEquations`: `a - b = 0`.
theorem sub_eq_zero_of_eq' (a b : ℝ) (h : a = b) : a - b = 0 := by
  rw [h]; ring

theorem lt_of_not_ge {a b : ℝ} (h : ¬a ≥ b) : a < b := _root_.lt_of_not_ge h

theorem mul_self_sqrt' {a : ℝ} (h : 0 ≤ a) : Real.sqrt a * Real.sqrt a = a :=
  Real.mul_self_sqrt h

end ProofLang.Native.Real
