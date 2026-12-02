/-
Indexed families in plain Lean 4: the like-for-like baseline for
Families.prooflang (see COMPARISON.md). The proofs are the ProofLang
file's `by:` blocks, word for word.

Vectors carry their length in their type; the order and the even numbers
are predicates defined by their rules.
-/
import Mathlib.Tactic.Linarith

namespace FamiliesBaseline

/-- A vector of `n` elements of `α`. -/
inductive Vec (α : Type) : ℕ → Type where
  | nil : Vec α 0
  | cons {n : ℕ} (x : α) (xs : Vec α n) : Vec α (n + 1)

open Vec

/-- The number of elements, counted. -/
def length {α : Type} {n : ℕ} : Vec α n → ℕ
  | nil => 0
  | cons _ xs => length xs + 1

/-- The sum of the elements. -/
def total {n : ℕ} : Vec ℕ n → ℕ
  | nil => 0
  | cons x xs => x + total xs

/-- Every element is at most `b`. -/
def allBelow {n : ℕ} : Vec ℕ n → ℕ → Prop
  | nil, _ => True
  | cons x xs, b => x ≤ b ∧ allBelow xs b

/-- The first element of a vector that has one. -/
def head {n : ℕ} : Vec ℕ (n + 1) → ℕ
  | cons x _ => x

/-- The order on ℕ by its rules. -/
inductive Le (a : ℕ) : ℕ → Prop where
  | refl : Le a a
  | step (m : ℕ) (h : Le a m) : Le a (m + 1)

/-- The even numbers by their rules. -/
inductive Even : ℕ → Prop where
  | zero : Even 0
  | step (n : ℕ) (h : Even n) : Even (n + 2)

theorem length_eq {α : Type} {n : ℕ} (v : Vec α n) : length v = n := by
  induction v with
  | nil => rfl
  | cons x xs ih => simp only [length, ih]

theorem total_le {n : ℕ} (v : Vec ℕ n) (b : ℕ) (h : allBelow v b) :
    total v ≤ n * b := by
  induction v with
  | nil => simp only [total, Nat.zero_mul, Nat.le_refl]
  | cons x xs ih =>
    simp only [allBelow] at h
    have hs := ih h.2
    simp only [total, Nat.succ_mul]
    omega

theorem le_of_le (a b : ℕ) (h : Le a b) : a ≤ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step m _ ih => omega

theorem le_add (a b c : ℕ) (h : Le a b) : a ≤ b + c := by
  induction h with
  | refl => omega
  | step m _ ih => omega

theorem even_ne_one (n : ℕ) (h : Even n) : n ≠ 1 := by
  induction h with
  | zero => decide
  | step m _ ih => omega

theorem length_two : length (cons 5 (cons 7 nil)) = 2 := by
  rfl

theorem head_cons {n : ℕ} (x : ℕ) (xs : Vec ℕ n) : head (cons x xs) = x := by
  rfl

theorem one_cons (v : Vec ℕ 1) : ∃ x : ℕ, v = cons x nil := by
  cases v with
  | cons x xs =>
    cases xs
    exact ⟨x, rfl⟩

end FamiliesBaseline
