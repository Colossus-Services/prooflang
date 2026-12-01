/-
Real sequences, Cauchy and geometric, in plain Lean 4 with Mathlib: the
like-for-like baseline for Sequences.prooflang (see COMPARISON.md). The
proofs are the ProofLang file's `by:` blocks, word for word.

Convergence, the Cauchy property and the partial sums are spelled out, as a
first course states them.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

namespace SequencesBaseline

/-- `u n → L`, ε–N style. -/
def ConvergesTo (u : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |u n - L| < ε

/-- The terms get arbitrarily close to each other. -/
def Cauchy (u : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ m n : ℕ, m ≥ N → n ≥ N → |u m - u n| < ε

/-- `1 + r + … + r ^ (n - 1)`. -/
def geomSum (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => geomSum r k + r ^ k

-- A convergent sequence is Cauchy.
theorem convergent_cauchy (u : ℕ → ℝ) (L : ℝ) (h : ConvergesTo u L) : Cauchy u := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
  refine ⟨N, fun m n hm hn => ?_⟩
  have e₁ := hN m hm
  have e₂ := hN n hn
  have t := abs_sub_le (u m) L (u n)
  rw [abs_sub_comm L (u n)] at t
  linarith

-- A Cauchy sequence is bounded from some index on.
theorem cauchy_eventually_bounded (u : ℕ → ℝ) (h : Cauchy u) :
    ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |u n| ≤ |u N| + 1 := by
  obtain ⟨N, hN⟩ := h 1 (by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have e := hN n N hn (le_refl N)
  have t := abs_add_le (u n - u N) (u N)
  rw [sub_add_cancel] at t
  linarith

/-- The largest `|u k|` for `k < n` (0 for none). -/
def maxAbs (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (maxAbs u k) |u k|

-- Each of the first `n` terms is at most their largest.
theorem le_maxAbs (u : ℕ → ℝ) (k n : ℕ) (h : k < n) : |u k| ≤ maxAbs u n := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero k)
  | succ m ih =>
    simp only [maxAbs]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
    · exact le_trans (ih hlt) (le_max_left _ _)
    · rw [heq]
      exact le_max_right _ _

-- A Cauchy sequence is bounded.
theorem cauchy_bounded (u : ℕ → ℝ) (h : Cauchy u) : ∃ M : ℝ, ∀ n : ℕ, |u n| ≤ M := by
  obtain ⟨N, hN⟩ := cauchy_eventually_bounded u h
  refine ⟨max (maxAbs u N) (|u N| + 1), fun n => ?_⟩
  by_cases hn : n < N
  · exact le_trans (le_maxAbs u n N hn) (le_max_left _ _)
  · exact le_trans (hN n (by omega)) (le_max_right _ _)

-- So is a convergent sequence.
theorem convergent_bounded (u : ℕ → ℝ) (L : ℝ) (h : ConvergesTo u L) :
    ∃ M : ℝ, ∀ n : ℕ, |u n| ≤ M := by
  exact cauchy_bounded u (convergent_cauchy u L h)

-- The partial sums, in closed form: `(1 - r) · (1 + … + r^(n-1)) = 1 - r^n`.
theorem geom_closed (r : ℝ) (n : ℕ) : (1 - r) * geomSum r n = 1 - r ^ n := by
  induction n with
  | zero =>
    rw [geomSum, pow_zero]
    ring
  | succ k ih =>
    rw [geomSum, mul_add, ih, pow_succ]
    ring

-- `r ^ n → 0` for `0 ≤ r < 1`.
theorem pow_tendsto_zero (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    ConvergesTo (fun n => r ^ n) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε h1
  refine ⟨N, fun n hn => ?_⟩
  have hle : r ^ n ≤ r ^ N := pow_le_pow_of_le_one h0 (le_of_lt h1) hn
  have hpos : 0 ≤ r ^ n := pow_nonneg h0 n
  rw [sub_zero, abs_of_nonneg hpos]
  linarith

-- The geometric series converges to `1 / (1 - r)` for `0 ≤ r < 1`.
theorem geom_converges (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    ConvergesTo (geomSum r) (1 / (1 - r)) := by
  intro ε hε
  have hd : 1 - r > 0 := by linarith
  obtain ⟨N, hN⟩ := pow_tendsto_zero r h0 h1 (ε * (1 - r)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have e := hN n hn
  have c := geom_closed r n
  have q : geomSum r n - 1 / (1 - r) = -(r ^ n) / (1 - r) := by
    field_simp
    linarith
  rw [q, abs_div, abs_neg, abs_of_pos hd]
  rw [sub_zero] at e
  rw [div_lt_iff₀ hd]
  linarith

end SequencesBaseline
