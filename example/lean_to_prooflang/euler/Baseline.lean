/-
Euler's theorem, proved elementarily in Lean 4 — the like-for-like baseline
for the ProofLang version (see COMPARISON.md).

Mathlib proves `Nat.ModEq.pow_totient` through group theory: the units of
`ZMod n` form a group of order φ(n), and Lagrange's theorem gives
`x ^ card = 1`. This file uses only Mathlib's *elementary* library (finite
sets and products, gcd, `ModEq`) and the classic argument:

  Let R be the residues r < n coprime to n, so |R| = φ(n). Multiplication by
  a (coprime to n) permutes R modulo n, hence ∏ (a·r) ≡ ∏ r, i.e.
  a^φ(n) · ∏ r ≡ ∏ r; and ∏ r is coprime to n, so it cancels.

No `ZMod`, units, orders or Lagrange appear in any proof below.
-/
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.BigOperators

open Finset

namespace EulerBaseline

/-- The residues `r < n` coprime to `n` (exactly the set `Nat.totient`
counts). -/
def residues (n : ℕ) : Finset ℕ :=
  (range n).filter (fun r => n.Coprime r)

theorem card_residues (n : ℕ) : (residues n).card = Nat.totient n := rfl

/-- Multiplication by `a` (coprime to `n`) maps residues to residues. -/
theorem mul_mod_mem (a n r : ℕ) (ha : Nat.Coprime a n) (hr : r ∈ residues n) :
    a * r % n ∈ residues n := by
  simp only [residues, mem_filter, mem_range] at hr ⊢
  obtain ⟨hrn, hcop⟩ := hr
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  have h : Nat.gcd n (a * r) = 1 := Nat.Coprime.mul_right ha.symm hcop
  show Nat.gcd n (a * r % n) = 1
  rw [Nat.gcd_comm, ← Nat.gcd_rec]
  exact h

/-- …injectively: `a·r ≡ a·s` cancels to `r ≡ s`, and residues are `< n`. -/
theorem mul_mod_injective (a n : ℕ) (ha : Nat.Coprime a n) :
    Set.InjOn (fun r => a * r % n) (residues n) := by
  intro r hr s hs h
  simp only [residues, coe_filter, mem_range, Set.mem_ofPred_eq] at hr hs
  have hrs : r ≡ s [MOD n] :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm ha) h
  rw [Nat.ModEq, Nat.mod_eq_of_lt hr.1, Nat.mod_eq_of_lt hs.1] at hrs
  exact hrs

/-- So multiplication by `a` permutes the residues modulo `n`: an injective
map of a finite set into itself is onto. -/
theorem image_mul_mod (a n : ℕ) (ha : Nat.Coprime a n) :
    (residues n).image (fun r => a * r % n) = residues n := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    exact mul_mod_mem a n r ha hr
  · rw [card_image_of_injOn (mul_mod_injective a n ha)]

/-- The products agree: `∏ (a·r mod n) = ∏ r` over the residues. -/
theorem prod_mul_mod (a n : ℕ) (ha : Nat.Coprime a n) :
    ∏ r ∈ residues n, (a * r % n) = ∏ r ∈ residues n, r := by
  conv_rhs => rw [← image_mul_mod a n ha]
  rw [prod_image (mul_mod_injective a n ha)]

/-- **Euler's theorem**: `a ^ φ(n) ≡ 1 [MOD n]` for `a` coprime to `n`. -/
theorem euler (a n : ℕ) (ha : Nat.Coprime a n) :
    a ^ Nat.totient n ≡ 1 [MOD n] := by
  have hP : Nat.Coprime (∏ r ∈ residues n, r) n :=
    Nat.Coprime.prod_left fun r hr => (mem_filter.mp hr).2.symm
  have key : a ^ Nat.totient n * ∏ r ∈ residues n, r ≡
      1 * ∏ r ∈ residues n, r [MOD n] := by
    rw [one_mul, ← card_residues, ← prod_const, ← prod_mul_distrib]
    calc ∏ r ∈ residues n, (a * r)
        ≡ ∏ r ∈ residues n, (a * r % n) [MOD n] := by
          simp only [Nat.ModEq]
          rw [prod_nat_mod]
      _ = ∏ r ∈ residues n, r := prod_mul_mod a n ha
  exact Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hP) key

/-- φ(p) = p - 1 for p prime. -/
theorem totient_prime (p : ℕ) (hp : p.Prime) : (residues p).card = p - 1 := by
  rw [card_residues]
  exact Nat.totient_prime hp

/-- **Fermat's little theorem**, as a corollary. -/
theorem fermat (a p : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a) :
    a ^ (p - 1) ≡ 1 [MOD p] := by
  rw [← totient_prime p hp, card_residues]
  exact euler a p ((Nat.Prime.coprime_iff_not_dvd hp).mpr ha).symm

end EulerBaseline
