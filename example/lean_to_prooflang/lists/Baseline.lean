/-
Lists and rose trees in plain Lean 4: the like-for-like baseline for
Lists.prooflang (see COMPARISON.md). The proofs are the ProofLang file's
`by:` blocks, word for word.

`Rose α` is a nested type through Lean's own `List`: it occurs inside
`List (Rose α)`, the list of a node's children. Functions on it come in
pairs (a tree's, a list of trees'), defined together; so do the theorems,
each proof calling the other on the parts, a structural recursion Lean
checks.
-/
import Mathlib.Tactic.Ring

namespace ListsBaseline

/-- The number of elements. -/
def len (xs : List ℕ) : ℕ :=
  match xs with
  | [] => 0
  | _ :: rest => len rest + 1

/-- Every element twice as large. -/
def double (xs : List ℕ) : List ℕ :=
  match xs with
  | [] => []
  | x :: rest => (2 * x) :: double rest

/-- Doubling keeps the length. -/
theorem len_double (xs : List ℕ) : len (double xs) = len xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [double, len, ih]

/-- A labelled node and its children. -/
inductive Rose (α : Type) where
  | node (label : α) (kids : List (Rose α)) : Rose α

mutual
/-- The number of nodes. -/
def size (r : Rose ℕ) : ℕ :=
  match r with
  | .node _ ks => sizes ks + 1
def sizes (ks : List (Rose ℕ)) : ℕ :=
  match ks with
  | [] => 0
  | r :: rest => size r + sizes rest
end

mutual
/-- The sum of the labels. -/
def total (r : Rose ℕ) : ℕ :=
  match r with
  | .node x ks => x + totals ks
def totals (ks : List (Rose ℕ)) : ℕ :=
  match ks with
  | [] => 0
  | r :: rest => total r + totals rest
end

mutual
/-- Every label one more. -/
def bump (r : Rose ℕ) : Rose ℕ :=
  match r with
  | .node x ks => .node (x + 1) (bumps ks)
def bumps (ks : List (Rose ℕ)) : List (Rose ℕ) :=
  match ks with
  | [] => []
  | r :: rest => bump r :: bumps rest
end

/-- The root's label: a match that does not recurse. -/
def root (r : Rose ℕ) : ℕ :=
  match r with
  | .node x _ => x

mutual
/-- The number of nodes, whatever the labels. -/
def count (α : Type) (r : Rose α) : ℕ :=
  match r with
  | .node _ ks => counts α ks + 1
def counts (α : Type) (ks : List (Rose α)) : ℕ :=
  match ks with
  | [] => 0
  | r :: rest => count α r + counts α rest
end

/-- Bumping adds one to the root's label. -/
theorem root_bump (r : Rose ℕ) : root (bump r) = root r + 1 := by
  match r with
  | .node x ks => simp only [bump, root]

/-- A leaf is one node, at any label type. -/
theorem count_leaf (α : Type) (x : α) : count α (.node x []) = 1 := by
  simp only [count, counts]

/-- A tree has at least one node. -/
theorem size_pos (r : Rose ℕ) : 0 < size r := by
  match r with
  | .node x ks => simp [size]

mutual
/-- Bumping keeps the shape. -/
theorem size_bump (r : Rose ℕ) : size (bump r) = size r := by
  match r with
  | .node x ks =>
    have ih := sizes_bumps ks
    simp only [bump, size, ih]

theorem sizes_bumps (ks : List (Rose ℕ)) : sizes (bumps ks) = sizes ks := by
  match ks with
  | .nil => simp only [bumps]
  | .cons r rest =>
    have ih₁ := size_bump r
    have ih₂ := sizes_bumps rest
    simp only [bumps, sizes, ih₁, ih₂]
end

mutual
/-- Bumping adds one per node to the sum. -/
theorem total_bump (r : Rose ℕ) : total (bump r) = total r + size r := by
  match r with
  | .node x ks =>
    have ih := totals_bumps ks
    simp only [bump, total, size, ih]
    omega

theorem totals_bumps (ks : List (Rose ℕ)) :
    totals (bumps ks) = totals ks + sizes ks := by
  match ks with
  | .nil => simp only [bumps, totals, sizes]
  | .cons r rest =>
    have ih₁ := total_bump r
    have ih₂ := totals_bumps rest
    simp only [bumps, totals, sizes, ih₁, ih₂]
    omega
end

mutual
/-- A copy of a tree, at any label type. -/
def copy (α : Type) (r : Rose α) : Rose α :=
  match r with
  | .node x ks => .node x (copies α ks)
def copies (α : Type) (ks : List (Rose α)) : List (Rose α) :=
  match ks with
  | [] => []
  | r :: rest => copy α r :: copies α rest
end

mutual
/-- Copying keeps the number of nodes. -/
theorem count_copy (α : Type) (r : Rose α) : count α (copy α r) = count α r := by
  match r with
  | .node x ks =>
    have ih := counts_copies α ks
    simp only [copy, count, ih]

theorem counts_copies (α : Type) (ks : List (Rose α)) :
    counts α (copies α ks) = counts α ks := by
  match ks with
  | .nil => simp only [copies]
  | .cons r rest =>
    have ih₁ := count_copy α r
    have ih₂ := counts_copies α rest
    simp only [copies, counts, ih₁, ih₂]
end

end ListsBaseline
