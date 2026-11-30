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

/-- Near `a`, `f` moves at most `(|d| + 1)·|x − a|`: the quotient is within
1 of `d` there. -/
theorem deriv_bounded (f : ℝ → ℝ) (d a : ℝ) (hf : HasDerivative f d a) :
    ∃ δ : ℝ, δ > 0 ∧ ∀ x : ℝ, |x - a| < δ → |f x - f a| ≤ (|d| + 1) * |x - a| := by
  obtain ⟨δ, hδ, h⟩ := hf 1 (by norm_num)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  rcases eq_or_ne x a with hxa | hxa
  · rw [hxa, sub_self, sub_self, abs_zero, mul_zero]
  · have hne : x - a ≠ 0 := sub_ne_zero.mpr hxa
    have hpos : 0 < |x - a| := abs_pos.mpr hne
    have e := h x ⟨hpos, hx⟩
    have q : f x - f a = (f x - f a) / (x - a) * (x - a) :=
      (div_mul_cancel₀ (f x - f a) hne).symm
    have t := abs_add_le ((f x - f a) / (x - a) - d) d
    have s : (f x - f a) / (x - a) - d + d = (f x - f a) / (x - a) := by ring
    rw [s] at t
    rw [q, abs_mul]
    have hq : |(f x - f a) / (x - a)| ≤ |d| + 1 := by linarith
    exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

/-- A function with a derivative at `a` is continuous there. -/
theorem deriv_continuous (f : ℝ → ℝ) (d a : ℝ) (hf : HasDerivative f d a) :
    ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ x : ℝ, |x - a| < δ → |f x - f a| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := deriv_bounded f d a hf
  have hd : |d| + 1 > 0 := by positivity
  refine ⟨min δ (ε / (|d| + 1)), lt_min hδ (by positivity), fun x hx => ?_⟩
  have b := h x (lt_of_lt_of_le hx (min_le_left _ _))
  have c : |x - a| < ε / (|d| + 1) := lt_of_lt_of_le hx (min_le_right _ _)
  calc |f x - f a| ≤ (|d| + 1) * |x - a| := b
    _ < (|d| + 1) * (ε / (|d| + 1)) := mul_lt_mul_of_pos_left c hd
    _ = ε := by field_simp

/-- The product rule: `(f·g)' = f'·g + f·g'`. -/
theorem mul_deriv (f g k : ℝ → ℝ) (d₁ d₂ a : ℝ) (hf : HasDerivative f d₁ a)
    (hg : HasDerivative g d₂ a) (hk : ∀ x : ℝ, k x = f x * g x) :
    HasDerivative k (d₁ * g a + f a * d₂) a := by
  intro ε hε
  have p₁ : |g a| + 1 > 0 := by positivity
  have p₂ : |f a| + 1 > 0 := by positivity
  have p₃ : |d₁| + 1 > 0 := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (ε / 3 / (|g a| + 1)) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / 3 / (|f a| + 1)) (by positivity)
  obtain ⟨δ₃, hδ₃, h₃⟩ := deriv_continuous g d₂ a hg
    (min 1 (ε / 3 / (|d₁| + 1))) (lt_min one_pos (by positivity))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun x hx => ?_⟩
  have hx₁ : |x - a| < δ₁ := lt_of_lt_of_le hx.2 (min_le_left _ _)
  have hx₂ : |x - a| < δ₂ :=
    lt_of_lt_of_le hx.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hx₃ : |x - a| < δ₃ :=
    lt_of_lt_of_le hx.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have e₁ := h₁ x ⟨hx.1, hx₁⟩
  have e₂ := h₂ x ⟨hx.1, hx₂⟩
  have e₃ := h₃ x hx₃
  have near : |g x - g a| < 1 := lt_of_lt_of_le e₃ (min_le_left _ _)
  have small : |g x - g a| < ε / 3 / (|d₁| + 1) :=
    lt_of_lt_of_le e₃ (min_le_right _ _)
  have q : (k x - k a) / (x - a) - (d₁ * g a + f a * d₂) =
      ((f x - f a) / (x - a) - d₁) * g x + d₁ * (g x - g a)
        + f a * ((g x - g a) / (x - a) - d₂) := by
    rw [hk x, hk a]; ring
  have gx : |g x| ≤ |g a| + 1 := by
    have t := abs_add_le (g x - g a) (g a)
    rw [sub_add_cancel] at t
    linarith
  have b₁ : |((f x - f a) / (x - a) - d₁) * g x| < ε / 3 := by
    rw [abs_mul]
    calc |(f x - f a) / (x - a) - d₁| * |g x|
        ≤ (|g a| + 1) * |(f x - f a) / (x - a) - d₁| := by
          nlinarith [mul_le_mul_of_nonneg_left gx (abs_nonneg ((f x - f a) / (x - a) - d₁))]
      _ < (|g a| + 1) * (ε / 3 / (|g a| + 1)) := mul_lt_mul_of_pos_left e₁ p₁
      _ = ε / 3 := by field_simp
  have b₂ : |d₁ * (g x - g a)| < ε / 3 := by
    rw [abs_mul]
    calc |d₁| * |g x - g a|
        ≤ (|d₁| + 1) * |g x - g a| := by nlinarith [abs_nonneg (g x - g a)]
      _ < (|d₁| + 1) * (ε / 3 / (|d₁| + 1)) := mul_lt_mul_of_pos_left small p₃
      _ = ε / 3 := by field_simp
  have b₃ : |f a * ((g x - g a) / (x - a) - d₂)| < ε / 3 := by
    rw [abs_mul]
    calc |f a| * |(g x - g a) / (x - a) - d₂|
        ≤ (|f a| + 1) * |(g x - g a) / (x - a) - d₂| := by
          nlinarith [abs_nonneg ((g x - g a) / (x - a) - d₂)]
      _ < (|f a| + 1) * (ε / 3 / (|f a| + 1)) := mul_lt_mul_of_pos_left e₂ p₂
      _ = ε / 3 := by field_simp
  rw [q]
  have t₁ := abs_add_le (((f x - f a) / (x - a) - d₁) * g x + d₁ * (g x - g a))
    (f a * ((g x - g a) / (x - a) - d₂))
  have t₂ := abs_add_le (((f x - f a) / (x - a) - d₁) * g x) (d₁ * (g x - g a))
  linarith

/-- The chain rule with an affine inner function: `f(m·x + b)` has
derivative `m·d` at `a` when `f` has `d` at `m·a + b` (and `m ≠ 0`). -/
theorem comp_affine_deriv (f k : ℝ → ℝ) (m b d a : ℝ) (hm : m ≠ 0)
    (hf : HasDerivative f d (m * a + b)) (hk : ∀ x : ℝ, k x = f (m * x + b)) :
    HasDerivative k (m * d) a := by
  intro ε hε
  have pm : |m| > 0 := abs_pos.mpr hm
  have p : |m| + 1 > 0 := by positivity
  obtain ⟨δ, hδ, h⟩ := hf (ε / (|m| + 1)) (by positivity)
  refine ⟨δ / (|m| + 1), by positivity, fun x hx => ?_⟩
  have hne : x - a ≠ 0 := abs_pos.mp hx.1
  have dy : m * x + b - (m * a + b) = m * (x - a) := by ring
  have ny : 0 < |m * x + b - (m * a + b)| := by
    rw [dy, abs_mul]; exact mul_pos pm hx.1
  have cy : |m * x + b - (m * a + b)| < δ := by
    rw [dy, abs_mul]
    calc |m| * |x - a| ≤ (|m| + 1) * |x - a| := by nlinarith [abs_nonneg (x - a)]
      _ < (|m| + 1) * (δ / (|m| + 1)) := mul_lt_mul_of_pos_left hx.2 p
      _ = δ := by field_simp
  have e := h (m * x + b) ⟨ny, cy⟩
  have q : (k x - k a) / (x - a) =
      m * ((f (m * x + b) - f (m * a + b)) / (m * x + b - (m * a + b))) := by
    rw [hk x, hk a, dy, mul_div_assoc', mul_div_mul_left _ _ hm]
  rw [q, ← mul_sub, abs_mul]
  calc |m| * |(f (m * x + b) - f (m * a + b)) / (m * x + b - (m * a + b)) - d|
      ≤ (|m| + 1) * |(f (m * x + b) - f (m * a + b)) / (m * x + b - (m * a + b)) - d| := by
        nlinarith [abs_nonneg ((f (m * x + b) - f (m * a + b)) / (m * x + b - (m * a + b)) - d)]
    _ < (|m| + 1) * (ε / (|m| + 1)) := mul_lt_mul_of_pos_left e p
    _ = ε := by field_simp

end DerivativeBaseline
