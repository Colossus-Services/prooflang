/-
Ring identities and inequalities over ℝ in plain Lean 4 with Mathlib: the
like-for-like baseline for Inequalities.prooflang (see COMPARISON.md). The
proofs are the ProofLang file's `by:` blocks, word for word.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InequalitiesBaseline

theorem square_of_sum (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

theorem difference_of_squares (a b : ℝ) : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  ring

theorem cube_of_sum (a b : ℝ) :
    (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by
  ring

theorem linear_bound (x y : ℝ) (h1 : x + y ≤ 10) (h2 : x - y ≤ 2) : x ≤ 6 := by
  linarith

theorem strict_chain (a b c : ℝ) (h1 : a < b) (h2 : b ≤ c) : a < c + 1 := by
  linarith

theorem linear_system (x y : ℝ) (h1 : x + 2 * y = 4) (h2 : x - y = 1) : x = 2 := by
  linarith

theorem no_such_number (x : ℝ) (h1 : x > 1) (h2 : x < 0) : x = 7 := by
  linarith

theorem two_mul_le_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem four_mul_le_sq_add (a b : ℝ) : 4 * a * b ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem sum_of_squares (a b c : ℝ) :
    a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem product_positive (a b : ℝ) (ha : a > 0) (hb : b > 0) : a * b > 0 := by
  nlinarith

theorem square_plus_one (x : ℝ) : x ^ 2 + 1 > 0 := by
  positivity

theorem monotone_sum (a b c : ℝ) (h1 : a ≤ b) (h2 : 0 ≤ c) : a + c ≤ b + 2 * c := by
  calc a + c ≤ b + c := by linarith
    _ ≤ b + 2 * c := by linarith

end InequalitiesBaseline
