/-
Euclid's theorem, self-contained in Lean 4 — the like-for-like baseline for
the ProofLang version (see COMPARISON.md).

The textbook argument with no Mathlib: our own `Prime` and `factorial`, a
prime factor for every m ≥ 2 (strong induction), and Euclid's theorem:
for every n there is a prime p ≥ n, namely a prime factor of n! + 1.
-/
namespace Baseline

/-- `p` is prime: at least 2, and its only divisors are 1 and itself. -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => simp [factorial]
  | succ k ih => simp only [factorial]; exact Nat.mul_pos (Nat.succ_pos k) ih

/-- Every `d` with `1 ≤ d ≤ n` divides `n!`. -/
theorem dvd_factorial (d n : Nat) (h1 : 0 < d) (h2 : d ≤ n) :
    d ∣ factorial n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [factorial]
    rcases Nat.lt_or_eq_of_le h2 with h | h
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)
    · subst h
      exact Nat.dvd_mul_right _ _

/-- Every `m ≥ 2` has a prime factor: if `m` is not prime it has a proper
divisor `d`, and `d` has one by strong induction. -/
theorem exists_prime_factor (m : Nat) (hm : 2 ≤ m) :
    ∃ p, Prime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : Prime m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · have h : ¬ ∀ d, d ∣ m → d = 1 ∨ d = m := fun h => hp ⟨hm, h⟩
      rw [Classical.not_forall] at h
      obtain ⟨d, hd⟩ := h
      rw [Classical.not_imp, not_or] at hd
      obtain ⟨hdm, hd1, hdm'⟩ := hd
      have hd0 : d ≠ 0 := by
        rintro rfl
        rw [Nat.zero_dvd] at hdm
        omega
      have hle : d ≤ m := Nat.le_of_dvd (by omega) hdm
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hdm⟩

/-- **Euclid**: for every `n` there is a prime `p ≥ n`. -/
theorem euclid (n : Nat) : ∃ p, n ≤ p ∧ Prime p := by
  have hpos := factorial_pos n
  obtain ⟨p, hp, hpd⟩ := exists_prime_factor (factorial n + 1) (by omega)
  refine ⟨p, ?_, hp⟩
  apply Nat.le_of_not_lt
  intro hlt
  have h1 : p ∣ factorial n := dvd_factorial p n (by have := hp.1; omega) (by omega)
  have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hpd
  have := Nat.le_of_dvd (by decide) h2
  have := hp.1
  omega

end Baseline
