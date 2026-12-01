/-
Trees and forests in plain Lean 4: the like-for-like baseline for
Forests.prooflang (see COMPARISON.md). The proofs are the ProofLang file's
`by:` blocks, word for word.

`Tree` and `Forest` are defined together (a mutual block), and so are the
functions on them and the theorems about them: each proof calls the other
on the parts, a structural recursion Lean checks.
-/
import Mathlib.Tactic.Ring

namespace ForestsBaseline

mutual
/-- A node with a label and its children. -/
inductive Tree where
  | node (label : ℕ) (children : Forest) : Tree
/-- No trees, or a tree and more. -/
inductive Forest where
  | nil : Forest
  | cons (first : Tree) (rest : Forest) : Forest
end

mutual
/-- The number of nodes. -/
def size (t : Tree) : ℕ :=
  match t with
  | .node _ f => sizeF f + 1
def sizeF (f : Forest) : ℕ :=
  match f with
  | .nil => 0
  | .cons t g => size t + sizeF g
end

mutual
/-- The sum of the labels. -/
def sum (t : Tree) : ℕ :=
  match t with
  | .node x f => x + sumF f
def sumF (f : Forest) : ℕ :=
  match f with
  | .nil => 0
  | .cons t g => sum t + sumF g
end

mutual
/-- Every label doubled. -/
def double (t : Tree) : Tree :=
  match t with
  | .node x f => .node (2 * x) (doubleF f)
def doubleF (f : Forest) : Forest :=
  match f with
  | .nil => .nil
  | .cons t g => .cons (double t) (doubleF g)
end

/-- A tree has at least one node. -/
theorem size_pos (t : Tree) : 0 < size t := by
  match t with
  | .node x f => simp [size]

theorem sizeF_nonneg (f : Forest) : 0 ≤ sizeF f := by
  omega

mutual
/-- Doubling keeps the shape. -/
theorem size_double (t : Tree) : size (double t) = size t := by
  match t with
  | .node x f =>
    have ih := sizeF_doubleF f
    simp only [double, size, ih]

theorem sizeF_doubleF (f : Forest) : sizeF (doubleF f) = sizeF f := by
  match f with
  | .nil => simp only [doubleF]
  | .cons t g =>
    have ih₁ := size_double t
    have ih₂ := sizeF_doubleF g
    simp only [doubleF, sizeF, ih₁, ih₂]
end

mutual
/-- Doubling doubles the sum. -/
theorem sum_double (t : Tree) : sum (double t) = 2 * sum t := by
  match t with
  | .node x f =>
    have ih := sumF_doubleF f
    simp only [double, sum, ih]
    ring

theorem sumF_doubleF (f : Forest) : sumF (doubleF f) = 2 * sumF f := by
  match f with
  | .nil => simp only [doubleF, sumF]
  | .cons t g =>
    have ih₁ := sum_double t
    have ih₂ := sumF_doubleF g
    simp only [doubleF, sumF, ih₁, ih₂]
    ring
end

/-- Adding the size never makes the sum smaller. -/
theorem sum_le (t : Tree) : sum t ≤ sum t + size t := by
  omega

theorem sumF_le (f : Forest) : sumF f ≤ sumF f + sizeF f := by
  omega

end ForestsBaseline
