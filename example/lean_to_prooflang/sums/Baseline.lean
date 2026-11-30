/-
Proofs by induction, in plain Lean 4 with Mathlib: the like-for-like
baseline for the ProofLang modules (see COMPARISON.md). Sums defined by
recursion (of the naturals, of the odd numbers, of the squares, of the
powers of two), a bound by powers of two, and Bernoulli's inequality.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SumBaseline

/-- `0 + 1 + … + n`. -/
def sum : ℕ → ℕ
  | 0 => 0
  | k + 1 => sum k + (k + 1)

/-- `1 + 3 + … + (2n − 1)`, the first `n` odd numbers. -/
def oddSum : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddSum k + (2 * k + 1)

/-- `1² + 2² + … + n²`. -/
def squareSum : ℕ → ℕ
  | 0 => 0
  | k + 1 => squareSum k + (k + 1) ^ 2

/-- `1 + 2 + 4 + … + 2ⁿ⁻¹`. -/
def geometric : ℕ → ℕ
  | 0 => 0
  | k + 1 => geometric k + 2 ^ k

theorem gauss (n : ℕ) : 2 * sum n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sum]
    rw [mul_add, ih]
    ring

theorem odd_sum (n : ℕ) : oddSum n = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [oddSum]
    rw [ih]
    ring

theorem square_sum (n : ℕ) : 6 * squareSum n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [squareSum]
    rw [mul_add, ih]
    ring

theorem geometric_sum (n : ℕ) : geometric n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [geometric]
    rw [pow_succ]
    omega

theorem lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := k)
    omega

theorem bernoulli (x : ℝ) (hx : -1 ≤ x) (n : ℕ) : 1 + n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have h₁ : (1 + k * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h₂ : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    nlinarith

end SumBaseline
