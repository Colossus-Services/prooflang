/-
The completeness of the reals, in plain Lean 4 with Mathlib: the
like-for-like baseline for Completeness.prooflang (see COMPARISON.md). The
proofs are the ProofLang file's `by:` blocks, word for word.

Upper bounds, boundedness and convergence are spelled out, as a first
course states them; the supremum is Mathlib's `sSup`.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace CompletenessBaseline

/-- `b` bounds `S` from above. -/
def UpperBound (S : Set ℝ) (b : ℝ) : Prop := ∀ x ∈ S, x ≤ b

/-- `S` has an upper bound. -/
def BoundedAbove (S : Set ℝ) : Prop := ∃ b : ℝ, UpperBound S b

/-- `u n → L`, ε–N style. -/
def ConvergesTo (u : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |u n - L| < ε

/-- The values of a sequence. -/
def Values (u : ℕ → ℝ) : Set ℝ := {y : ℝ | ∃ n : ℕ, u n = y}

-- The supremum bounds the set.
theorem sup_bounds (S : Set ℝ) (x : ℝ) (hS : BoundedAbove S) (hx : x ∈ S) :
    x ≤ sSup S := by
  obtain ⟨b, hb⟩ := hS
  exact le_csSup ⟨b, hb⟩ hx

-- It is the least bound.
theorem sup_least (S : Set ℝ) (b : ℝ) (hne : ∃ x : ℝ, x ∈ S) (hb : UpperBound S b) :
    sSup S ≤ b := by
  obtain ⟨x, hx⟩ := hne
  exact csSup_le ⟨x, hx⟩ hb

-- Below the supremum by any ε > 0 there is an element.
theorem sup_approx (S : Set ℝ) (ε : ℝ) (hne : ∃ x : ℝ, x ∈ S) (hε : ε > 0) :
    ∃ x : ℝ, x ∈ S ∧ sSup S - ε < x := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨x, hx, hlt⟩ := exists_lt_of_lt_csSup ⟨y, hy⟩ (sub_lt_self _ hε)
  exact ⟨x, hx, hlt⟩

-- The supremum lies between any element and any bound.
theorem sup_between (S : Set ℝ) (x b : ℝ) (hb : UpperBound S b) (hx : x ∈ S) :
    x ≤ sSup S ∧ sSup S ≤ b := by
  exact ⟨le_csSup ⟨b, hb⟩ hx, csSup_le ⟨x, hx⟩ hb⟩

-- Each term is one of the values.
theorem value_mem (u : ℕ → ℝ) (n : ℕ) : u n ∈ Values u := by
  exact ⟨n, rfl⟩

-- A sequence has values.
theorem values_nonempty (u : ℕ → ℝ) : ∃ y : ℝ, y ∈ Values u := by
  exact ⟨u 0, value_mem u 0⟩

-- A bound of the terms bounds the values.
theorem values_bounded (u : ℕ → ℝ) (M : ℝ) (hb : ∀ n : ℕ, u n ≤ M) :
    BoundedAbove (Values u) := by
  refine ⟨M, fun y hy => ?_⟩
  obtain ⟨n, hn⟩ := hy
  rw [← hn]
  exact hb n

-- A monotone bounded sequence converges, to the supremum of its values.
theorem monotone_converges (u : ℕ → ℝ) (M : ℝ)
    (hmono : ∀ m n : ℕ, m ≤ n → u m ≤ u n) (hb : ∀ n : ℕ, u n ≤ M) :
    ConvergesTo u (sSup (Values u)) := by
  intro ε hε
  obtain ⟨y, hy, hlt⟩ := sup_approx (Values u) ε (values_nonempty u) hε
  obtain ⟨N, hN⟩ := hy
  refine ⟨N, fun n hn => ?_⟩
  have h₁ : u N ≤ u n := hmono N n hn
  have h₂ := sup_bounds (Values u) (u n) (values_bounded u M hb) (value_mem u n)
  rw [abs_lt]
  constructor <;> linarith

end CompletenessBaseline
