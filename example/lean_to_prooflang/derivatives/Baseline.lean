/-
Derivatives of real functions at a point, by ε–δ difference quotients, in
plain Lean 4 with Mathlib: the like-for-like baseline for the ProofLang
modules (see COMPARISON.md). The derivative is spelled out (`HasDerivative`)
rather than taken from Mathlib's filters, as a first course states it.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace DerivativeBaseline

/-- `f` has derivative `d` at `a`: its difference quotient tends to `d`. -/
def HasDerivative (f : ℝ → ℝ) (d a : ℝ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧
    ∀ x : ℝ, 0 < |x - a| ∧ |x - a| < δ → |(f x - f a) / (x - a) - d| < ε

theorem const_deriv (f : ℝ → ℝ) (c a : ℝ) (h : ∀ x : ℝ, f x = c) :
    HasDerivative f 0 a := by
  intro ε hε
  refine ⟨1, by norm_num, fun x _ => ?_⟩
  rw [h x, h a, sub_self, zero_div, sub_zero, abs_zero]
  exact hε

theorem id_deriv (f : ℝ → ℝ) (a : ℝ) (h : ∀ x : ℝ, f x = x) :
    HasDerivative f 1 a := by
  intro ε hε
  refine ⟨1, by norm_num, fun x hx => ?_⟩
  have hne : x - a ≠ 0 := abs_pos.mp hx.1
  rw [h x, h a, div_self hne, sub_self, abs_zero]
  exact hε

theorem linear_deriv (f : ℝ → ℝ) (m b a : ℝ) (h : ∀ x : ℝ, f x = m * x + b) :
    HasDerivative f m a := by
  intro ε hε
  refine ⟨1, by norm_num, fun x hx => ?_⟩
  have hne : x - a ≠ 0 := abs_pos.mp hx.1
  have e : (f x - f a) / (x - a) = m := by
    rw [h x, h a]; field_simp; ring
  rw [e, sub_self, abs_zero]
  exact hε

theorem square_deriv (f : ℝ → ℝ) (a : ℝ) (h : ∀ x : ℝ, f x = x * x) :
    HasDerivative f (2 * a) a := by
  intro ε hε
  refine ⟨ε, hε, fun x hx => ?_⟩
  have hne : x - a ≠ 0 := abs_pos.mp hx.1
  have e : (f x - f a) / (x - a) = x + a := by
    rw [h x, h a]; field_simp; ring
  have g : x + a - 2 * a = x - a := by ring
  rw [e, g]
  exact hx.2

theorem add_deriv (f g k : ℝ → ℝ) (d₁ d₂ a : ℝ) (hf : HasDerivative f d₁ a)
    (hg : HasDerivative g d₂ a) (hk : ∀ x : ℝ, k x = f x + g x) :
    HasDerivative k (d₁ + d₂) a := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (ε / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / 2) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
  have e₁ := h₁ x ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left δ₁ δ₂)⟩
  have e₂ := h₂ x ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_right δ₁ δ₂)⟩
  have q : (k x - k a) / (x - a) - (d₁ + d₂) =
      ((f x - f a) / (x - a) - d₁) + ((g x - g a) / (x - a) - d₂) := by
    rw [hk x, hk a]; ring
  have t := abs_add_le ((f x - f a) / (x - a) - d₁) ((g x - g a) / (x - a) - d₂)
  rw [q]
  linarith

theorem scalar_deriv (f k : ℝ → ℝ) (c d a : ℝ) (hf : HasDerivative f d a)
    (hk : ∀ x : ℝ, k x = c * f x) : HasDerivative k (c * d) a := by
  intro ε hε
  have hc : |c| + 1 > 0 := by positivity
  obtain ⟨δ, hδ, h⟩ := hf (ε / (|c| + 1)) (by positivity)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have e := h x hx
  have q : (k x - k a) / (x - a) - c * d = c * ((f x - f a) / (x - a) - d) := by
    rw [hk x, hk a]; ring
  rw [q, abs_mul]
  calc |c| * |(f x - f a) / (x - a) - d|
      ≤ (|c| + 1) * |(f x - f a) / (x - a) - d| := by
        nlinarith [abs_nonneg ((f x - f a) / (x - a) - d)]
    _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left e hc
    _ = ε := by field_simp

end DerivativeBaseline
