/-
The completeness of the reals, in plain Lean 4 with Mathlib: the
like-for-like baseline for Completeness.prooflang (see COMPARISON.md). The
proofs are the ProofLang file's `by:` blocks, word for word.

Upper bounds, boundedness and convergence are spelled out, as a first
course states them; the supremum is Mathlib's `sSup`.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt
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

/-- `b` bounds `S` from below. -/
def LowerBound (S : Set ℝ) (b : ℝ) : Prop := ∀ x ∈ S, b ≤ x

/-- `S` has a lower bound. -/
def BoundedBelow (S : Set ℝ) : Prop := ∃ b : ℝ, LowerBound S b

-- The infimum is below every element of a set bounded below.
theorem inf_bounds (S : Set ℝ) (x : ℝ) (hS : BoundedBelow S) (hx : x ∈ S) :
    sInf S ≤ x := by
  obtain ⟨b, hb⟩ := hS
  exact csInf_le ⟨b, hb⟩ hx

-- It is the greatest lower bound.
theorem inf_greatest (S : Set ℝ) (b : ℝ) (hne : ∃ x : ℝ, x ∈ S) (hb : LowerBound S b) :
    b ≤ sInf S := by
  obtain ⟨x, hx⟩ := hne
  exact le_csInf ⟨x, hx⟩ hb

-- The supremum of a sequence bounds its terms.
theorem value_le_supseq (u : ℕ → ℝ) (n : ℕ) (hb : BoundedAbove (Values u)) :
    u n ≤ iSup u := by
  exact le_ciSup hb n

-- It is the supremum of its values.
theorem supseq_values (u : ℕ → ℝ) : iSup u = sSup (Values u) := by
  rfl

/-- The reals whose square is below 2. -/
def Below2 : Set ℝ := {x : ℝ | x * x < 2}

-- `√2` is the supremum of the reals whose square is below 2.
theorem sqrt_two_sup : sSup Below2 = Real.sqrt 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h0mem : (0 : ℝ) ∈ Below2 := by
    show (0 : ℝ) * 0 < 2
    norm_num
  have hne : Set.Nonempty Below2 := ⟨0, h0mem⟩
  have hub : ∀ x ∈ Below2, x ≤ Real.sqrt 2 := by
    intro x hx
    have hx2 : x * x < 2 := hx
    by_contra h
    have hlt : Real.sqrt 2 < x := lt_of_not_ge h
    nlinarith
  have hbdd : BddAbove Below2 := ⟨Real.sqrt 2, hub⟩
  apply le_antisymm (csSup_le hne hub)
  by_contra h
  have hlt : sSup Below2 < Real.sqrt 2 := lt_of_not_ge h
  have h0 : (0 : ℝ) ≤ sSup Below2 := le_csSup hbdd h0mem
  have ht : (sSup Below2 + Real.sqrt 2) / 2 ∈ Below2 := by
    show (sSup Below2 + Real.sqrt 2) / 2 * ((sSup Below2 + Real.sqrt 2) / 2) < 2
    nlinarith
  have := le_csSup hbdd ht
  linarith

end CompletenessBaseline
