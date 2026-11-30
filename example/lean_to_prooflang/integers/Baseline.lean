/-
Number theory over the integers, in plain Lean 4 with Mathlib: the
like-for-like baseline for the ProofLang modules (see COMPARISON.md).
Divisibility with negatives, parity, Euclidean division and congruences,
with parity and congruence spelled out as a first course states them
rather than taken from Mathlib (`Even`, `Int.ModEq`).
-/
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace IntegerBaseline

/-- `n` is even: twice an integer. -/
def IsEven (n : ℤ) : Prop := ∃ k : ℤ, n = 2 * k

/-- `n` is odd: twice an integer, plus one. -/
def IsOdd (n : ℤ) : Prop := ∃ k : ℤ, n = 2 * k + 1

/-- `a ≡ b (mod n)`: `n` divides their difference. -/
def Congruent (n a b : ℤ) : Prop := n ∣ a - b

theorem dvd_neg (a b : ℤ) (h : a ∣ b) : a ∣ -b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by rw [hk]; ring⟩

theorem dvd_trans (a b c : ℤ) (h₁ : a ∣ b) (h₂ : b ∣ c) : a ∣ c := by
  obtain ⟨k, hk⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨k * m, by rw [hm, hk]; ring⟩

theorem dvd_combination (a b c x y : ℤ) (h₁ : a ∣ b) (h₂ : a ∣ c) :
    a ∣ b * x + c * y := by
  obtain ⟨k, hk⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨k * x + m * y, by rw [hk, hm]; ring⟩

theorem even_or_odd (n : ℤ) : IsEven n ∨ IsOdd n := by
  rcases Int.emod_two_eq n with h | h
  · left; exact ⟨n / 2, by omega⟩
  · right; exact ⟨n / 2, by omega⟩

theorem even_add (a b : ℤ) (ha : IsEven a) (hb : IsEven b) : IsEven (a + b) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨m, hm⟩ := hb
  exact ⟨k + m, by rw [hk, hm]; ring⟩

theorem odd_mul (a b : ℤ) (ha : IsOdd a) (hb : IsOdd b) : IsOdd (a * b) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨m, hm⟩ := hb
  exact ⟨2 * k * m + k + m, by rw [hk, hm]; ring⟩

theorem square_sub_even (n : ℤ) : IsEven (n ^ 2 - n) := by
  rcases even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨2 * k ^ 2 - k, by rw [hk]; ring⟩
  · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩

theorem div_add_mod (a b : ℤ) : b * (a / b) + a % b = a :=
  Int.mul_ediv_add_emod a b

theorem mod_bounds (a b : ℤ) (hb : b > 0) : 0 ≤ a % b ∧ a % b < b :=
  ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a hb⟩

theorem congruent_add (n a b c d : ℤ) (h₁ : Congruent n a b) (h₂ : Congruent n c d) :
    Congruent n (a + c) (b + d) := by
  obtain ⟨k, hk⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨k + m, by linarith⟩

theorem congruent_mul (n a b c d : ℤ) (h₁ : Congruent n a b) (h₂ : Congruent n c d) :
    Congruent n (a * c) (b * d) := by
  obtain ⟨k, hk⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  have ha : a = b + n * k := by linarith
  have hc : c = d + n * m := by linarith
  exact ⟨b * m + k * d + n * k * m, by rw [ha, hc]; ring⟩

theorem congruent_pow (n a b : ℤ) (h : Congruent n a b) (k : ℕ) :
    Congruent n (a ^ k) (b ^ k) := by
  induction k with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact congruent_mul n _ _ _ _ ih h

theorem bezout (a b : ℤ) : ∃ u v : ℤ, (Int.gcd a b : ℤ) = a * u + b * v :=
  ⟨Int.gcdA a b, Int.gcdB a b, Int.gcd_eq_gcd_ab a b⟩

end IntegerBaseline
