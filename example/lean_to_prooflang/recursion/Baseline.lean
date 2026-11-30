/-
Strong induction, in plain Lean 4 with Mathlib: the like-for-like baseline
for the ProofLang modules (see COMPARISON.md). The Fibonacci numbers, whose
recursion reaches two steps back, and the prime factor of every number from
2 on, without Mathlib's lemma for it.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RecursionBaseline

/-- The Fibonacci numbers. -/
def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => fib k + fib (k + 1)

/-- `fib 0 + fib 1 + … + fib n`. -/
def fibSum : ℕ → ℕ
  | 0 => 0
  | k + 1 => fibSum k + fib (k + 1)

/-- `p` is prime: at least 2, and divisible by 1 and itself only. -/
def Prime (p : ℕ) : Prop := p ≥ 2 ∧ ∀ d : ℕ, d ∣ p → d = 1 ∨ d = p

theorem fib_pos (n : ℕ) (h : n ≥ 1) : fib n ≥ 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_or_ge n 3 with hn | hn
    · obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
      · decide
      · decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have := ih (k + 2) (by omega) (by omega)
      show fib (k + 1) + fib (k + 2) ≥ 1
      omega

theorem fib_lt (n : ℕ) : fib n < 2 ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · decide
      · decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have a := ih k (by omega)
      have b := ih (k + 1) (by omega)
      show fib k + fib (k + 1) < 2 ^ (k + 2)
      rw [Nat.pow_succ, Nat.pow_succ]
      rw [Nat.pow_succ] at b
      omega

theorem fib_sum (n : ℕ) : fibSum n + 1 = fib (n + 2) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show fibSum k + fib (k + 1) + 1 = fib (k + 1) + fib (k + 2)
    omega

theorem odd_part (n : ℕ) (h : n ≥ 1) : ∃ k m, n = 2 ^ k * m ∧ m % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · obtain ⟨k, m, hk, hm⟩ := ih (n / 2) (Nat.div_lt_self (by omega) (by decide)) (by omega)
      have hhalf : n = 2 * (n / 2) := by omega
      refine ⟨k + 1, m, ?_, hm⟩
      rw [hhalf, hk]
      ring
    · exact ⟨0, n, by ring, hn⟩

theorem prime_factor (m : ℕ) (h : m ≥ 2) : ∃ p, Prime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : Prime m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · have hall : ¬ ∀ d, d ∣ m → d = 1 ∨ d = m := fun hall => hp ⟨h, hall⟩
      rw [Classical.not_forall] at hall
      obtain ⟨d, hd⟩ := hall
      rw [Classical.not_imp, not_or] at hd
      obtain ⟨hdm, hd1, hdm'⟩ := hd
      have hd0 : d ≠ 0 := by
        rintro rfl
        rw [Nat.zero_dvd] at hdm
        omega
      have hle : d ≤ m := Nat.le_of_dvd (by omega) hdm
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hdm⟩

end RecursionBaseline
