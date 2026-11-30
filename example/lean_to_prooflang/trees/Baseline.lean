/-
Structural induction on user-defined types, in plain Lean 4 with Mathlib:
the like-for-like baseline for the ProofLang modules (see COMPARISON.md).
Binary trees (their size, their leaves, their mirror image) and lists of
natural numbers (their length, appending).
-/
import Mathlib.Tactic.Linarith

namespace TreeBaseline

/-- A binary tree with no labels. -/
inductive Tree where
  | leaf
  | node (l r : Tree)

/-- The number of internal nodes. -/
def size : Tree → ℕ
  | .leaf => 0
  | .node l r => size l + size r + 1

/-- The number of leaves. -/
def leaves : Tree → ℕ
  | .leaf => 1
  | .node l r => leaves l + leaves r

/-- The tree reflected left to right. -/
def mirror : Tree → Tree
  | .leaf => .leaf
  | .node l r => .node (mirror r) (mirror l)

/-- A list of natural numbers. -/
inductive NatList where
  | nil
  | cons (head : ℕ) (tail : NatList)

/-- `xs` then `ys`. -/
def append : NatList → NatList → NatList
  | .nil, ys => ys
  | .cons h t, ys => .cons h (append t ys)

/-- The number of elements. -/
def length : NatList → ℕ
  | .nil => 0
  | .cons _ t => length t + 1

theorem leaves_size (t : Tree) : leaves t = size t + 1 := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    simp only [leaves, size]
    omega

theorem mirror_mirror (t : Tree) : mirror (mirror t) = t := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    simp only [mirror]
    rw [ihl, ihr]

theorem size_mirror (t : Tree) : size (mirror t) = size t := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    simp only [mirror, size]
    omega

theorem length_append (xs ys : NatList) :
    length (append xs ys) = length xs + length ys := by
  induction xs with
  | nil => simp only [append, length, Nat.zero_add]
  | cons h t ih =>
    simp only [append, length]
    omega

theorem append_nil (xs : NatList) : append xs .nil = xs := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp only [append]
    rw [ih]

theorem append_assoc (xs ys zs : NatList) :
    append (append xs ys) zs = append xs (append ys zs) := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp only [append]
    rw [ih]

end TreeBaseline
