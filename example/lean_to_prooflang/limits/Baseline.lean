/-
Limits of real sequences, ε–N style, in plain Lean 4 with Mathlib: the
like-for-like baseline for Limits.prooflang (see COMPARISON.md). The
proofs are the ProofLang file's `by:` blocks, word for word.

Convergence is spelled out (`ConvergesTo`) rather than taken from Mathlib's
filters, as a first course states it.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace LimitsBaseline

/-- `u n → L`. -/
def ConvergesTo (u : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |u n - L| < ε

theorem const_converges (u : ℕ → ℝ) (c : ℝ) (h : ∀ n : ℕ, u n = c) :
    ConvergesTo u c := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  rw [h n, sub_self, abs_zero]
  exact hε

theorem add_converges (u v w : ℕ → ℝ) (a b : ℝ) (hu : ConvergesTo u a)
    (hv : ConvergesTo v b) (hw : ∀ n : ℕ, w n = u n + v n) :
    ConvergesTo w (a + b) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hu (ε / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := hv (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have e₁ := h₁ n (le_of_max_le_left hn)
  have e₂ := h₂ n (le_of_max_le_right hn)
  have t := abs_add_le (u n - a) (v n - b)
  rw [hw n]
  calc |u n + v n - (a + b)| = |u n - a + (v n - b)| := by ring_nf
    _ < ε := by linarith

theorem limit_unique (u : ℕ → ℝ) (a b : ℝ) (ha : ConvergesTo u a)
    (hb : ConvergesTo u b) : a = b := by
  by_contra hab
  have hpos : |a - b| > 0 := abs_pos.mpr (sub_ne_zero.mpr hab)
  obtain ⟨N₁, h₁⟩ := ha (|a - b| / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := hb (|a - b| / 2) (by linarith)
  have e₁ := h₁ (max N₁ N₂) (le_max_left N₁ N₂)
  have e₂ := h₂ (max N₁ N₂) (le_max_right N₁ N₂)
  have t := abs_sub_le a (u (max N₁ N₂)) b
  rw [abs_sub_comm] at e₁
  linarith

theorem eventually_bounded (u : ℕ → ℝ) (a : ℝ) (hu : ConvergesTo u a) :
    ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |u n| ≤ |a| + 1 := by
  obtain ⟨N, hN⟩ := hu 1 (by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have e := hN n hn
  have t := abs_add_le (u n - a) a
  rw [sub_add_cancel] at t
  linarith

theorem squeeze (l u v : ℕ → ℝ) (L : ℝ) (hl : ConvergesTo l L)
    (hv : ConvergesTo v L) (h₁ : ∀ n : ℕ, l n ≤ u n) (h₂ : ∀ n : ℕ, u n ≤ v n) :
    ConvergesTo u L := by
  intro ε hε
  obtain ⟨N₁, e₁⟩ := hl ε hε
  obtain ⟨N₂, e₂⟩ := hv ε hε
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have a₁ := abs_lt.mp (e₁ n (le_of_max_le_left hn))
  have a₂ := abs_lt.mp (e₂ n (le_of_max_le_right hn))
  have b₁ := h₁ n
  have b₂ := h₂ n
  rw [abs_lt]
  constructor <;> linarith [a₁.1, a₁.2, a₂.1, a₂.2]

theorem inv_succ_converges (u : ℕ → ℝ) (h : ∀ n : ℕ, u n = 1 / (n + 1)) :
    ConvergesTo u 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have pos : (n : ℝ) + 1 > 0 := by positivity
  rw [h n, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ pos]
  rw [div_lt_iff₀ hε] at hN
  nlinarith

end LimitsBaseline
