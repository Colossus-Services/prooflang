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

open Lean.Grind.CommRing in
theorem ring_eq (ctx : Context ℝ) (a b : Expr) (h : a.toPoly = b.toPoly) :
    a.denote ctx = b.denote ctx := by
  rw [← Expr.denote_toPoly, ← Expr.denote_toPoly, h]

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

end ProofLang.Native.Real
