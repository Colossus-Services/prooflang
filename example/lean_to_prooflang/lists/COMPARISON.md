# Lists and rose trees: Lean 4 and ProofLang

Ten theorems about ProofLang's `List` (Lean's), and about a rose tree
whose children are a `List` of trees: `Rose(α)` is a *nested* type with a
parameter, occurring inside `List(Rose(α))`.

- doubling every element keeps a list's length;
- bumping adds one to the root's label (since 0.62.0);
- a leaf is one node, at any label type (since 0.62.0);
- a tree has at least one node;
- adding one to every label keeps the size of a tree, and of a list of
  trees;
- it adds one per node to the sum of the labels, of a tree and of a list;
- copying a tree, or a list of trees, keeps its number of nodes, at any
  label type (since 0.66.0: a mutual pair generic in `α`).

`List` is matched on by its constructors, `nil` and `cons(head, tail)`
(since 0.59.0; Lean's `List.nil` and `List.cons`). The tree functions come
in pairs defined together (`mutual definition`), one on a tree and one on
a list of trees; so do the theorems (`mutual theorem`), which Lean checks
as one structural recursion through the nesting.

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Lists.prooflang`](Lists.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (10/10), ProofLang's kernel without Lean (10/10), and `verify --offline` (10/10) |
| [`ListsAutomated.prooflang`](ListsAutomated.prooflang) | nine of them again, by `strategy induction` (and `count_leaf` by `strategy automatic`) | Lean (9/9), ProofLang's kernel without Lean (9/9), and `verify --offline` (9/9) |

## Without Lean

| Version | Proved natively | Proved by Lean |
|---|---|---|
| v0.58.0 | — (`List` had no constructors to match on) | — |
| v0.59.0 | **11 of 11** | **11 of 11** |
| v0.62.0 | **15 of 15** (with `root` and `count`) | **15 of 15** |
| v0.66.0 | **17 of 17** (with `count_copy` and `counts_copies`) | **17 of 17** |
| v0.68.0 | **19 of 19** (those two by `strategy induction` too) | **19 of 19** |

What v0.68.0 added:
- **`strategy induction` on generic mutual theorems.** `count_copy` and
  `counts_copies` in `ListsAutomated.prooflang` need no tactics: in Lean,
  each `match` arm's hypothesis is the sibling at the shared `α` and the
  field (`have ih₁ := counts_copies α ks`); without Lean, each case is
  proved by the portfolio under `α`, its fields and its hypotheses.

What v0.66.0 added:
- **Generic mutual theorems.** `count_copy(α: Type, r: Rose(α))` and its
  sibling share `α`. Without Lean, the group is proved under it: `α` is
  opened once, the block recursor runs at `Rose α`, and each `match` arm
  is a minor premise. A call is the field's hypothesis only if it passes
  `α` on unchanged (`counts_copies α ks`). Before, such a group needed
  Lean.

What v0.59.0 added:
- **`List`'s constructors.** A `match` on a list is Lean's `List.rec`,
  at its two universes, the motive's and the element type's; `cons(x,
  xs)` is `List.cons.{u} α x xs`. In a `by:` block, `induction xs with |
  nil => … | cons x rest ih => …` runs natively on lists too.
- **Nested types with parameters.** The groups over `Rose(ℕ)` and
  `List(Rose(ℕ))` are the block recursor at `ℕ` (`Rose.rec ℕ …`, and
  `Rose.rec_1` for the list of trees): mutual definitions, mutual
  induction and the mutual `by:` blocks alike.
- **Linking.** Lean's compilation (`brecOn` through the nesting) is
  proved equal to the native one at the parameters, so `verify --offline`
  is strict here.

## The two versions side by side

```lean
mutual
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
```

```
mutual theorem total_bump(r: Lists.Rose(ℕ)): Lists.total(Lists.bump(r)) = Lists.total(r) + Lists.size(r)

mutual theorem totals_bumps(ks: List(Lists.Rose(ℕ))): Lists.totals(Lists.bumps(ks)) = Lists.totals(ks) + Lists.sizes(ks)

proof total_bump: strategy induction(on = r)

proof totals_bumps: strategy induction(on = ks)
```

What v0.62.0 added:
- **A `match` that does not recurse** on a nested type (`root(r)`: `node(x,
  _) ↦ x`) is the recursor with every other motive `PUnit`, and links
  offline by cases, each `Eq.refl`.
- **A mutual pair generic in the labels** (`count(α: Type, r: Rose(α))`,
  `counts(α: Type, ks: List(Rose(α)))`): compiled under `α`, the block
  recursor at `α`, and linked offline at every `α`. A certificate now holds
  every member of a mutual group, even one the verified theorems do not
  mention (Lean's `count` does not mention `counts`).

## Limits

- Theorems in a mutual group are about one variable of a type of the
  block, after variables every member shares (`α`); any other assumption
  goes inside the statement.
- `size_pos` is a `match` proof: Lean's `induction` tactic does not take
  a nested type, so there is no `strategy induction` version of it.
