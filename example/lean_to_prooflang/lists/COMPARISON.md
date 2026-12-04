# Lists and rose trees: Lean 4 and ProofLang

Six theorems about ProofLang's `List` (Lean's), and about a rose tree
whose children are a `List` of trees: `Rose(α)` is a *nested* type with a
parameter, occurring inside `List(Rose(α))`.

- doubling every element keeps a list's length;
- a tree has at least one node;
- adding one to every label keeps the size of a tree, and of a list of
  trees;
- it adds one per node to the sum of the labels, of a tree and of a list.

`List` is matched on by its constructors, `nil` and `cons(head, tail)`
(since 0.59.0; Lean's `List.nil` and `List.cons`). The tree functions come
in pairs defined together (`mutual definition`), one on a tree and one on
a list of trees; so do the theorems (`mutual theorem`), which Lean checks
as one structural recursion through the nesting.

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Lists.prooflang`](Lists.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (6/6), ProofLang's kernel without Lean (6/6), and `verify --offline` (6/6) |
| [`ListsAutomated.prooflang`](ListsAutomated.prooflang) | five of them again, by `strategy induction` | Lean (5/5), ProofLang's kernel without Lean (5/5), and `verify --offline` (5/5) |

## Without Lean

| Version | Proved natively | Proved by Lean |
|---|---|---|
| v0.58.0 | — (`List` had no constructors to match on) | — |
| v0.59.0 | **11 of 11** | **11 of 11** |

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

## Limits

- The functions are on `Rose(ℕ)`, an instance of the type: a member
  generic in the parameter (`size(α: Type, r: Rose(α))`) still needs Lean.
- A `match` on a nested type that does not recurse (`node(_, _) ↦ 1`)
  needs the auxiliary types' motives, and also still needs Lean.
- `size_pos` is a `match` proof: Lean's `induction` tactic does not take
  a nested type, so there is no `strategy induction` version of it.
