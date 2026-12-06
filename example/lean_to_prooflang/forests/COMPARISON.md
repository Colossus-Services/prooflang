# Trees and forests: Lean 4 and ProofLang

Eight theorems about two types defined together, a *mutual* block: a
tree is a labelled node with a forest of children, and a forest is no
trees or a tree and more.

- a tree has at least one node, and a forest's size is a natural number;
- doubling every label keeps the size of a tree, and of a forest;
- it doubles the sum of the labels of a tree, and of a forest;
- adding the size never makes the sum smaller, for a tree or a forest.

The functions come in pairs defined together (`mutual definition`): a
tree's size calls its forest's, a forest's calls its trees' and its own.
So do the proofs: a theorem about trees uses the one about forests on the
children, and the forest's uses the tree's on its first tree. Each pair
is a `mutual theorem` group, which Lean checks as one structural
recursion over the block.

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Forests.prooflang`](Forests.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (8/8), `verify --offline` (8/8), ProofLang's kernel without Lean (**8/8** since v0.55.0; 3/8 in v0.53.0) |
| [`ForestsAutomated.prooflang`](ForestsAutomated.prooflang) | all eight again, each pair a `mutual theorem` group by `strategy induction` | Lean (8/8), `verify --offline` (8/8), ProofLang's kernel without Lean (**8/8**) |

## Without Lean

| Version | Proved natively | Proved by Lean |
|---|---|---|
| v0.52.0 | — (no mutual definitions) | — |
| v0.53.0 | **11 of 16** | **16 of 16** |
| v0.55.0 | **16 of 16** | **16 of 16** |

What v0.53.0 added:
- **Language:** `mutual definition` and `mutual theorem`. A run of them in
  the source is one group (any other declaration, a `proof` included,
  ends it), emitted as one Lean `mutual … end` block. A member's result
  type must be declared, as for any recursive definition.
- **Definitions without Lean:** the members that call each other (`size`
  and `sizeF`) compile to the block's recursor, one motive per type, a
  call on a field being that field's induction hypothesis.
- **Mutual induction:** `strategy induction(on = t)` on a `mutual theorem`
  proves each constructor case with the group's theorems at the fields as
  hypotheses. In Lean, a `match t with` whose arms state them as calls
  (`have ih₁ := sizeF_doubleF children`), which Lean checks are
  structural. Without Lean, the block recursor into `Prop`, the group's
  statements its motives: every theorem of the group is proved at once,
  none cited.
- **Linking:** Lean's compilation of a mutual group (`brecOn` over the
  block) is proved equal to the native one, member by member, by the
  block recursor. So `verify --offline` is strict here.

In v0.53.0 five of the tactic module's proofs needed Lean: four call
their sibling (`have ih := sizeF_doubleF f` inside a `match`), and
`size_pos` is a tactic `match t with`, which the native tactics did not
run. What v0.55.0 added:
- **`match x with | .c names => …`** on a project type runs as `cases`
  (with its alternatives), a mutual type's other types given `λ _, True`.
- **A mutual group of `by:` blocks** is proved by the block recursor, the
  group's statements its motives, each constructor case by the arm of its
  theorem's `match` for it. In the arm, a call of a theorem of the group
  on a field (`sizeF_doubleF f`) is that field's hypothesis; any other
  mention of one leaves the group to Lean, since it would cite what is
  being proved. `strategy induction` is the native way to the same
theorems, as the automated module shows. Its proofs do not cite the
tactic module's identical theorems: a mutual induction always proves its
group.

## The two versions side by side

```lean
mutual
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
```

```
mutual theorem sum_double(t: Forests.Tree): Forests.sum(Forests.double(t)) = 2 * Forests.sum(t)

mutual theorem sumF_doubleF(f: Forests.Forest): Forests.sumF(Forests.doubleF(f)) = 2 * Forests.sumF(f)

proof sum_double: strategy induction(on = t)

proof sumF_doubleF: strategy induction(on = f)
```

## Limits

- A theorem of a group proved by induction is about one variable
  (`mutual theorem t(x: T): …`), of a type without indices, after any
  variables every theorem of the group shares (since 0.68.0, `α: Type`
  in the lists example); any other assumption goes inside the statement. Two theorems of one
  group about the same type are refused: the recursor has one motive per
  type (state them as one, with `∧`).
- Without Lean, a mutual definition is `f(x: T) → R: match x:`, one arm
  per constructor, `R` not depending on `x`, and its component defines
  one function per type of the block, all with results in one universe.
- Nested types (rose trees through `List`) still have no native `match`
  or induction.
