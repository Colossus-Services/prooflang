/-
Series over ℝ, in plain Lean 4 with Mathlib: the like-for-like baseline for
Series.prooflang (see COMPARISON.md). The proofs are the ProofLang file's
`by:` blocks, word for word.

Convergence is spelled out, as a first course states it; the sums are
Mathlib's `Finset.sum` over `Finset.range n`.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

namespace SeriesBaseline

/-- `u n → L`, ε–N style. -/
def ConvergesTo (u : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |u n - L| < ε

-- A telescoping sum.
theorem telescope (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (a (k + 1) - a k) = a n - a 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

-- The geometric sum, in closed form.
theorem geom_sum (r : ℝ) (n : ℕ) :
    (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

-- `1/(1·2) + 1/(2·3) + … = 1 − 1/(n+1)`: the terms `u k` real.
theorem partial_fractions (u : ℕ → ℝ) (hu : ∀ k : ℕ, u k = 1 / ((k + 1) * (k + 2)))
    (n : ℕ) : ∑ k ∈ Finset.range n, u k = 1 - 1 / (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, hu m]
    push_cast
    field_simp
    ring

-- The partial sums of nonnegative terms increase.
theorem partial_mono (a : ℕ → ℝ) (h : ∀ k : ℕ, 0 ≤ a k) (n : ℕ) :
    ∑ k ∈ Finset.range n, a k ≤ ∑ k ∈ Finset.range (n + 1), a k := by
  rw [Finset.sum_range_succ]
  linarith [h n]

-- Term by term, the partial sums compare.
theorem partial_le (a b : ℕ → ℝ) (h : ∀ k : ℕ, a k ≤ b k) (n : ℕ) :
    ∑ k ∈ Finset.range n, a k ≤ ∑ k ∈ Finset.range n, b k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [h m]

-- The comparison test's bound.
theorem comparison_bounded (a b : ℕ → ℝ) (B : ℝ) (hab : ∀ k : ℕ, a k ≤ b k)
    (hB : ∀ n : ℕ, ∑ k ∈ Finset.range n, b k ≤ B) (n : ℕ) :
    ∑ k ∈ Finset.range n, a k ≤ B := by
  have h₁ := partial_le a b hab n
  have h₂ := hB n
  linarith

-- `∑ 1 / ((k + 1)(k + 2))` converges to 1.
theorem fractions_converge (u : ℕ → ℝ) (hu : ∀ k : ℕ, u k = 1 / ((k + 1) * (k + 2))) :
    ConvergesTo (fun n => ∑ k ∈ Finset.range n, u k) 1 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  show |(∑ k ∈ Finset.range n, u k) - 1| < ε
  rw [partial_fractions u hu n]
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hNε : 1 < N * ε := by
    have := (div_lt_iff₀ hε).mp hN
    linarith
  rw [show (1 : ℝ) - 1 / (n + 1) - 1 = -(1 / (n + 1)) by ring, abs_neg,
    abs_of_pos (by positivity), div_lt_iff₀ hpos]
  nlinarith

end SeriesBaseline
