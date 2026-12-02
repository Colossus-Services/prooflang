# Rose trees: Lean 4 and ProofLang

Five theorems about a *nested* type: a rose tree is a labelled node with
a sequence of children, and the sequence's type, `Seq(Rose)`, contains
the tree type itself.

- a tree has at least one node;
- adding one to every label keeps the size of a tree, and of a sequence
  of trees;
- it adds one per node to the sum of the labels, of a tree and of a
  sequence.

The functions come in pairs defined together (`mutual definition`), one
on a tree and one on a sequence of trees: a tree's size calls its
children's, a sequence's calls its first tree's and its rest's. So do the
theorems (`mutual theorem`), which Lean checks as one structural
recursion through the nesting.

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Roses.prooflang`](Roses.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (5/5), ProofLang's kernel without Lean (5/5), and `verify --offline` (5/5) |
| [`RosesAutomated.prooflang`](RosesAutomated.prooflang) | all five again, by `strategy induction` (and `size_pos` by `strategy automatic`) | Lean (5/5), ProofLang's kernel without Lean (5/5), and `verify --offline` (5/5) |

## Without Lean

| Version | Proved natively | Proved by Lean |
|---|---|---|
| v0.55.0 | 0 of 10 | 10 of 10 |
| v0.56.0 | **10 of 10** | **10 of 10** |

v0.55.0 compiled the nested type natively, but nothing on it: its
recursor has a motive for `Rose` and one for `Seq(Rose)`, and the mutual
machinery only knew the block's own types.

What v0.56.0 added:
- **Mutual groups over a nested occurrence.** A `mutual definition` or
  `mutual theorem` about `Seq(Rose)` is the recursor's second motive's:
  the native compiler, the mutual induction, the mutual `by:` blocks and
  `cases` all work from the recursor's motives' domains (the block's
  types, then its nested occurrences), each with its recursor (`Rose.rec`,
  `Rose.rec_1`).
- **The cases** of a sequence's theorem are `Seq`'s constructors at
  `Rose` (`more(head: Rose, tail: Seq(Rose))`): a field that is a tree has
  the tree theorem, one that is a sequence the sequence theorem.
- **Linking.** Lean's compilation (`brecOn` through the nesting) is
  proved equal to the native one, both members at once, so `verify
  --offline` is strict here.

## The two versions side by side

```lean
mutual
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
```

```
mutual theorem total_bump(r: Roses.Rose): Roses.total(Roses.bump(r)) = Roses.total(r) + Roses.size(r)

mutual theorem totals_bumps(ks: Roses.Seq(Roses.Rose)): Roses.totals(Roses.bumps(ks)) = Roses.totals(ks) + Roses.sizes(ks)

proof total_bump: strategy induction(on = r)

proof totals_bumps: strategy induction(on = ks)
```

## Limits

- The nesting goes through a project type (`Seq`). ProofLang's `List`
  has no constructors to match on, so `node(children: List(Rose))`
  compiles natively but has no definitions by `match` over its children.
- The nested type itself has no parameters or indices, and each member
  of a group is about one variable.
