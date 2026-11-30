/-
Continuity of real functions at a point, ε–δ style, in plain Lean 4 with
Mathlib: the like-for-like baseline for the ProofLang modules (see
COMPARISON.md). Continuity is spelled out (`ContinuousAt`) rather than taken
from Mathlib's topology, as a first course states it.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace ContinuityBaseline

/-- `f` is continuous at `a`. -/
def ContinuousAt (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ x : ℝ, |x - a| < δ → |f x - f a| < ε

theorem const_continuous (f : ℝ → ℝ) (c a : ℝ) (h : ∀ x : ℝ, f x = c) :
    ContinuousAt f a := by
  intro ε hε
  refine ⟨1, by norm_num, fun x _ => ?_⟩
  rw [h x, h a, sub_self, abs_zero]
  exact hε

theorem id_continuous (f : ℝ → ℝ) (a : ℝ) (h : ∀ x : ℝ, f x = x) :
    ContinuousAt f a := by
  intro ε hε
  refine ⟨ε, hε, fun x hx => ?_⟩
  rw [h x, h a]
  exact hx

theorem linear_continuous (f : ℝ → ℝ) (m b a : ℝ) (h : ∀ x : ℝ, f x = m * x + b) :
    ContinuousAt f a := by
  intro ε hε
  have hm : |m| + 1 > 0 := by positivity
  refine ⟨ε / (|m| + 1), by positivity, fun x hx => ?_⟩
  have e : f x - f a = m * (x - a) := by rw [h x, h a]; ring
  rw [e, abs_mul]
  calc |m| * |x - a| ≤ (|m| + 1) * |x - a| := by
        nlinarith [abs_nonneg (x - a)]
    _ < (|m| + 1) * (ε / (|m| + 1)) := by
        exact mul_lt_mul_of_pos_left hx hm
    _ = ε := by field_simp

theorem add_continuous (f g k : ℝ → ℝ) (a : ℝ) (hf : ContinuousAt f a)
    (hg : ContinuousAt g a) (hk : ∀ x : ℝ, k x = f x + g x) :
    ContinuousAt k a := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (ε / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / 2) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
  have e₁ := h₁ x (lt_of_lt_of_le hx (min_le_left δ₁ δ₂))
  have e₂ := h₂ x (lt_of_lt_of_le hx (min_le_right δ₁ δ₂))
  have t := abs_add_le (f x - f a) (g x - g a)
  rw [hk x, hk a]
  calc |f x + g x - (f a + g a)| = |f x - f a + (g x - g a)| := by ring_nf
    _ < ε := by linarith

theorem comp_continuous (f g k : ℝ → ℝ) (a : ℝ) (hg : ContinuousAt g a)
    (hf : ContinuousAt f (g a)) (hk : ∀ x : ℝ, k x = f (g x)) :
    ContinuousAt k a := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg δ₁ hδ₁
  refine ⟨δ₂, hδ₂, fun x hx => ?_⟩
  rw [hk x, hk a]
  exact h₁ (g x) (h₂ x hx)

theorem positive_near (f : ℝ → ℝ) (a : ℝ) (hf : ContinuousAt f a) (ha : f a > 0) :
    ∃ δ : ℝ, δ > 0 ∧ ∀ x : ℝ, |x - a| < δ → f x > 0 := by
  obtain ⟨δ, hδ, h⟩ := hf (f a) ha
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have e := abs_lt.mp (h x hx)
  linarith [e.1]

end ContinuityBaseline
