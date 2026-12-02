/-
Rose trees in plain Lean 4: the like-for-like baseline for Roses.prooflang
(see COMPARISON.md). The proofs are the ProofLang file's `by:` blocks, word
for word.

`Rose` is a nested type: it occurs inside `Seq Rose`, the sequence of a
node's children. Functions on it come in pairs (a tree's, a sequence's),
defined together; so do the theorems, each proof calling the other on the
parts, a structural recursion Lean checks.
-/
import Mathlib.Tactic.Ring

namespace RosesBaseline

/-- No elements, or one and more. -/
inductive Seq (α : Type) where
  | empty : Seq α
  | more (head : α) (tail : Seq α) : Seq α

/-- A labelled node and its children. -/
inductive Rose where
  | node (label : ℕ) (kids : Seq Rose) : Rose

mutual
/-- The number of nodes. -/
def size (r : Rose) : ℕ :=
  match r with
  | .node _ ks => sizes ks + 1
def sizes (ks : Seq Rose) : ℕ :=
  match ks with
  | .empty => 0
  | .more r rest => size r + sizes rest
end

mutual
/-- The sum of the labels. -/
def total (r : Rose) : ℕ :=
  match r with
  | .node x ks => x + totals ks
def totals (ks : Seq Rose) : ℕ :=
  match ks with
  | .empty => 0
  | .more r rest => total r + totals rest
end

mutual
/-- Every label one more. -/
def bump (r : Rose) : Rose :=
  match r with
  | .node x ks => .node (x + 1) (bumps ks)
def bumps (ks : Seq Rose) : Seq Rose :=
  match ks with
  | .empty => .empty
  | .more r rest => .more (bump r) (bumps rest)
end

/-- A tree has at least one node. -/
theorem size_pos (r : Rose) : 0 < size r := by
  match r with
  | .node x ks => simp [size]

mutual
/-- Bumping keeps the shape. -/
theorem size_bump (r : Rose) : size (bump r) = size r := by
  match r with
  | .node x ks =>
    have ih := sizes_bumps ks
    simp only [bump, size, ih]

theorem sizes_bumps (ks : Seq Rose) : sizes (bumps ks) = sizes ks := by
  match ks with
  | .empty => simp only [bumps]
  | .more r rest =>
    have ih₁ := size_bump r
    have ih₂ := sizes_bumps rest
    simp only [bumps, sizes, ih₁, ih₂]
end

mutual
/-- Bumping adds one per node to the sum. -/
theorem total_bump (r : Rose) : total (bump r) = total r + size r := by
  match r with
  | .node x ks =>
    have ih := totals_bumps ks
    simp only [bump, total, size, ih]
    omega

theorem totals_bumps (ks : Seq Rose) :
    totals (bumps ks) = totals ks + sizes ks := by
  match ks with
  | .empty => simp only [bumps, totals, sizes]
  | .more r rest =>
    have ih₁ := total_bump r
    have ih₂ := totals_bumps rest
    simp only [bumps, totals, sizes, ih₁, ih₂]
    omega
end

end RosesBaseline
