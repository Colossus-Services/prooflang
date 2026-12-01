/-
Infinitely branching trees in plain Lean 4: the like-for-like baseline
for Branching.prooflang (see COMPARISON.md). The proofs are the ProofLang
file's `by:` blocks, word for word.

`Ord` is a reflexive type: `lim` takes a function into `Ord`, one child
per natural number.
-/
import Mathlib.Tactic.Linarith

namespace BranchingBaseline

/-- Zero, a successor, or a limit of countably many trees. -/
inductive Ord where
  | zero : Ord
  | succ (o : Ord) : Ord
  | lim (f : ℕ → Ord) : Ord

open Ord

/-- Every successor doubled, every child of a limit too. -/
def double : Ord → Ord
  | zero => zero
  | succ p => succ (succ (double p))
  | lim f => lim (fun n => double (f n))

/-- `o` then `p` on top of it. -/
def add (o : Ord) : Ord → Ord
  | zero => o
  | succ q => succ (add o q)
  | lim f => lim (fun n => add o (f n))

/-- No limit anywhere. -/
def finite : Ord → Prop
  | zero => True
  | succ p => finite p
  | lim _ => False

/-- The successors on the way down, through each limit's first child. -/
def size : Ord → ℕ
  | zero => 0
  | succ p => size p + 1
  | lim f => size (f 0) + 1

theorem add_zero (o : Ord) : add o zero = o := by
  rfl

theorem finite_double (o : Ord) (h : finite o) : finite (double o) := by
  induction o with
  | zero => simp only [double, finite]
  | succ p ih =>
    simp only [finite] at h
    simp only [double, finite]
    exact ih h
  | lim f ih =>
    simp only [finite] at h

theorem size_double (o : Ord) (h : finite o) : size (double o) = 2 * size o := by
  induction o with
  | zero => rfl
  | succ p ih =>
    simp only [finite] at h
    simp only [double, size]
    rw [ih h]
    omega
  | lim f ih =>
    simp only [finite] at h

theorem finite_add (o p : Ord) (ho : finite o) (hp : finite p) :
    finite (add o p) := by
  induction p with
  | zero => simp only [add]; exact ho
  | succ q ih =>
    simp only [finite] at hp
    simp only [add, finite]
    exact ih hp
  | lim f ih =>
    simp only [finite] at hp

theorem size_add (o p : Ord) (hp : finite p) :
    size (add o p) = size o + size p := by
  induction p with
  | zero => rfl
  | succ q ih =>
    simp only [finite] at hp
    simp only [add, size]
    rw [ih hp]
    omega
  | lim f ih =>
    simp only [finite] at hp

end BranchingBaseline
