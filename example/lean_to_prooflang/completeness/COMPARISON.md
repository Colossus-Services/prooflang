# The completeness of the reals: Lean 4 and ProofLang

The supremum of a set of reals, and what it gives a first analysis course:

- the supremum bounds a bounded set;
- it is below every bound of a nonempty set;
- below it by any `ε > 0` there is an element;
- it lies between any element and any bound;
- a monotone bounded sequence converges, to the supremum of its values;
- the infimum is below every element and the greatest lower bound (since
  0.41.0);
- the supremum of a sequence, `⨆ n, u(n)`, bounds its terms and is the
  supremum of its values (0.41.0);
- `√2` is the supremum of the reals whose square is below 2 (0.41.0).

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
| [`Completeness.prooflang`](Completeness.prooflang) | the same statements in ProofLang (both with three lemmas on a sequence's values), with the baseline's tactic proofs word for word | Lean (13/13), ProofLang's kernel without Lean (13/13 since 0.44.0; 12/13 before, not `√2`), and `verify --offline` |
| [`CompletenessAutomated.prooflang`](CompletenessAutomated.prooflang) | `sup_between`, `inf_between` and `monotone_converges` again, in structured steps | Lean (3/3) and ProofLang's kernel without Lean (3/3) |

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

## `√2` natively (0.44.0)

Its tactic proof is Lean's, word for word, and since 0.44.0 the native
tactics run all of it:

- `have h0mem : (0 : ℝ) ∈ Below2 := by show (0 : ℝ) * 0 < 2; norm_num`:
  `∈` parses, and `show` accepts a goal that is the same up to definitional
  equality, through `Below2`'s definition and set-builder membership.
- `have hub : ∀ x ∈ Below2, x ≤ Real.sqrt 2`: a bounded binder, `∀ x, x ∈
  Below2 → …`, as Lean expands it.
- `sSup Below2` names `SupSet.sSup`, which Mathlib exports to the root.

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
    strategy automatic
```

- **`nonempty`, `bounded`, `mem`** cite the tactic module's lemmas on a
  sequence's values (`strategy search`).
- **`y`** is an element just below the supremum (`sup_approx`), and
  **`N`** the index it is the value at: `y ∈ Values(u)` unfolds to `∃ n:
  u(n) = y`.
- **`h₁`** is monotonicity at `N ≤ n`.
- The goal `|u(n) − Sup(Values(u))| < ε` is linear arithmetic over these
  and, since 0.38.0, `u(n) ≤ Sup(Values(u))`, which `strategy automatic`
  takes from `mem` and `bounded` itself (`le_csSup`). Before, it was a
  claim `h₂`, proved by `strategy search` citing `sup_bounds`; so were both
  halves of `sup_between`.

## The supremum in `strategy automatic` (0.38.0)

On a goal or hypotheses that mention `Sup(S)`, `strategy automatic` knows,
from the hypotheses about `S`:

- `x ≤ Sup(S)`, from `x ∈ S` and a bound (`le_csSup`; the project's
  `BoundedAbove(S)` is Mathlib's `BddAbove S` once unfolded);
- `Sup(S) ≤ b`, from `S` nonempty and `UpperBound(S, b)` (`csSup_le`).

Natively these are facts of `linarith`, each kept only when the kernel
accepts it. In Lean, a portfolio alternative tries each candidate (`try
have := le_csSup hb hx`) before `linarith`. Without a bound, nothing is
added: for an unbounded set, `sSup` is 0 and `x ≤ Sup(S)` is false.

The search steps come before `intro ε` where they can: with fewer
hypotheses in context, `strategy search` tries fewer applications of each
lemma.

## Limits

- `sSup`, `sInf` and `iSup` (of a sequence) at ℝ only: other orders would
  each need their instance in the native snapshot.
- An element just below the supremum (`sup_approx`) is still cited:
  `strategy automatic` knows the two bounds above, not the existence of
  such an element (an `∃`, which `linarith` does not produce).
