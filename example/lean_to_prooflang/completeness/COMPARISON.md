# The completeness of the reals: Lean 4 and ProofLang

The supremum of a set of reals, and what it gives a first analysis course:

- the supremum bounds a bounded set;
- it is below every bound of a nonempty set;
- below it by any `ε > 0` there is an element;
- it lies between any element and any bound;
- a monotone bounded sequence converges, to the supremum of its values.

Upper bounds, boundedness and convergence are ProofLang definitions, as a
first course states them. The supremum is Mathlib's `sSup`, named by an
extern:

```
extern Sup(S: Set(ℝ)) → ℝ = sSup from Mathlib.Algebra.Order.Archimedean.Real.Basic
```

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Completeness.prooflang`](Completeness.prooflang) | the same statements in ProofLang (both with three lemmas on a sequence's values), with the baseline's tactic proofs word for word | Lean (8/8), ProofLang's kernel without Lean (8/8), and `verify --offline` (8/8) |
| [`CompletenessAutomated.prooflang`](CompletenessAutomated.prooflang) | `sup_between` and `monotone_converges` again, in structured steps | Lean (2/2) and ProofLang's kernel without Lean (2/2) |

## What 0.36.0 added

- **An extern of a polymorphic constant, natively.** `sSup` has an
  implicit type and instance (`@SupSet.sSup ℝ inst S`), and is itself an
  export of the class field `SupSet.sSup`. The native snapshot carries its
  instance at ℝ (`ProofLang.Native.Real.extern.sSup := @SupSet.sSup ℝ _`),
  whose value is the term Lean elaborates `sSup S` to, and the extern
  compiles to it. An extern of another polymorphic constant is refused
  with that reason.
- **Linking it back.** Offline verification converts the certified
  statement back to ProofLang to compare hashes: `SupSet.sSup ℝ inst S`
  now reads as `Sup(S)`, its implicit arguments dropped. Its meaning is
  checked against Mathlib's pins (`SupSet.sSup` and ℝ's instance are
  library constants), with no `--trust-elaboration`.
- **The completeness lemmas at ℝ** for the native tactics: `le_csSup`,
  `csSup_le`, `exists_lt_of_lt_csSup`, and `sub_lt_self`.

## The automated module

```
proof monotone_converges:
    have nonempty: ∃ y ∈ ℝ: y ∈ Completeness.Values(u)
        strategy search
    have bounded: Completeness.BoundedAbove(Completeness.Values(u))
        strategy search
    intro ε, hε
    obtain y ∈ ℝ, hy: y ∈ Completeness.Values(u), hlt: Completeness.Sup(Completeness.Values(u)) - ε < y
        strategy search
    obtain N ∈ ℕ, hN: u(N) = y
    use N
    intro n, hn
    have h₁: u(N) ≤ u(n)
    have mem: u(n) ∈ Completeness.Values(u)
        strategy search
    have h₂: u(n) ≤ Completeness.Sup(Completeness.Values(u))
        strategy search
    strategy automatic
```

- **`nonempty`, `bounded`, `mem`** cite the tactic module's lemmas on a
  sequence's values (`strategy search`).
- **`y`** is an element just below the supremum (`sup_approx`), and
  **`N`** the index it is the value at: `y ∈ Values(u)` unfolds to `∃ n:
  u(n) = y`.
- **`h₁`** is monotonicity at `N ≤ n`, and **`h₂`** that the supremum
  bounds the values (`sup_bounds`).
- The goal `|u(n) − Sup(Values(u))| < ε` is linear arithmetic over these.

The search steps come before `intro ε` where they can: with fewer
hypotheses in context, `strategy search` tries fewer applications of each
lemma.

## Limits

- `sSup` only, at ℝ: `sInf`, and the supremum over other orders, would
  each need their instance in the native snapshot.
- The supremum's facts are cited, from Mathlib by the tactic module and
  from it by the automated one: `strategy automatic` knows nothing of
  `Sup`.
