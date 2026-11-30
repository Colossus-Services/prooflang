# Structural induction on your own types: Lean 4 and ProofLang

Six theorems about two user-defined types, each by induction on the
type's structure:

- **binary trees** (`leaf`, `node(l, r)`):
  - a tree has one more leaf than internal node;
  - mirroring a tree twice gives it back;
  - mirroring keeps the size;
- **lists of natural numbers** (`nil`, `cons(head, tail)`):
  - the length of `append(xs, ys)` is the sum of the lengths;
  - appending `nil` changes nothing;
  - appending is associative.

The types and the functions on them (`size`, `leaves`, `mirror`, `append`,
`length`) are ProofLang definitions by `match`, as in Lean. The other
examples work by induction on ℕ only.

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Trees.prooflang`](Trees.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (6/6), ProofLang's kernel without Lean (6/6), and `verify --offline` (6/6) |
| [`TreesAutomated.prooflang`](TreesAutomated.prooflang) | all six again, each by an `induction t` step with a block per constructor | Lean (6/6) and ProofLang's kernel without Lean (6/6) |

## Without Lean

| Version | Proved natively | Proved by Lean |
|---|---|---|
| v0.33.0 | 4 of 6 (the automated module did not compile) | 6 of 6 |
| v0.34.0 | **12 of 12** | **12 of 12** |

v0.33.0's native tactics ran `induction … with` on ℕ only. The tree
theorems were proved anyway, by the prover's own induction behind them,
but `length_append` and `append_assoc` were not: the prover tries the last
variable, not `xs`. Its `induction` step took ℕ only. What v0.34.0 added:

- **The language:** `induction t` on a project inductive type, then one
  block per constructor in order (see below).
- **Natively:** the step is `T.rec`. The tactic `induction xs with | nil
  => … | cons h t ih => …` runs on a project inductive type too, its cases
  matched to the constructors in order.

## The automated module

```
proof mirror_mirror:
    induction t
        leaf:
            strategy automatic
        node(l, r), ihl, ihr:
            have unfolded: Trees.mirror(Trees.mirror(Trees.node(l, r))) = Trees.node(Trees.mirror(Trees.mirror(l)), Trees.mirror(Trees.mirror(r)))
            strategy automatic
```

- **`leaf:`** proves the goal at `leaf`: `mirror(mirror(leaf)) = leaf`, by
  unfolding.
- **`node(l, r), ihl, ihr:`** proves it at `node(l, r)`, with `ihl:
  mirror(mirror(l)) = l` and `ihr: mirror(mirror(r)) = r` in context: one
  induction hypothesis per recursive field, named after the fields.
- **`unfolded`** is `mirror`'s definition twice, by unfolding. The goal
  then follows by rewriting with `unfolded`, `ihl` and `ihr`.

The cases follow the constructors in the order the type declares them,
and each names all of its constructor's fields. A case out of order, or a
wrong number of fields or hypotheses, is an error that says what was
expected.

## The two versions side by side

```lean
theorem append_assoc (xs ys zs : NatList) :
    append (append xs ys) zs = append xs (append ys zs) := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp only [append]
    rw [ih]
```

```
proof append_assoc:
    induction xs
        nil:
            strategy automatic
        cons(h, t), ih:
            have left: Trees.append(Trees.append(Trees.cons(h, t), ys), zs) = Trees.cons(h, Trees.append(Trees.append(t, ys), zs))
            have right: Trees.append(Trees.cons(h, t), Trees.append(ys, zs)) = Trees.cons(h, Trees.append(t, Trees.append(ys, zs)))
            strategy automatic
```

The structured proofs state each unfolding as a claim, where the tactic
versions write `simp only [append]`. That makes them longer.

## Limits

- Induction on a type without parameters or indices: no `List(α)` yet.
- No hypothesis may mention the variable, as for ℕ: state it in the goal
  instead.
- The unfoldings are claims. `strategy automatic` does not unfold a
  definition at a constructor by itself.
