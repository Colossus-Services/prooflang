# Real sequences, Cauchy and geometric: Lean 4 and ProofLang

Eight theorems about real sequences, as a first analysis course states
them:

- a convergent sequence is Cauchy;
- a Cauchy sequence is bounded from some index on;
- each of the first `n` terms is at most their largest, `maxAbs(u, n)`
  (since 0.45.0);
- a Cauchy sequence is bounded, by the larger of `maxAbs(u, N)` and the
  bound from `N` on, and so is a convergent one (0.45.0);
- the geometric partial sums in closed form, `(1 − r) · (1 + r + … +
  rⁿ⁻¹) = 1 − rⁿ`, by induction;
- `rⁿ → 0` for `0 ≤ r < 1`;
- the geometric series converges to `1 / (1 − r)` for `0 ≤ r < 1`.

Convergence, the Cauchy property and the partial sums (`geomSum`, by
recursion on `n`) are ProofLang definitions.

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Sequences.prooflang`](Sequences.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (8/8), ProofLang's kernel without Lean (8/8), and `verify --offline` (8/8) |
| [`SequencesAutomated.prooflang`](SequencesAutomated.prooflang) | seven of them again, in structured steps | Lean (7/7) and ProofLang's kernel without Lean (7/7) |

## What the example tested, and what 0.42.0 added

The example was written to exercise 0.38.0 to 0.41.0 together: `|·|`
bounds split by `strategy automatic`, an induction, a `strategy search`
in a context of a dozen hypotheses, and the quotients of the geometric
series. What it found missing, and 0.42.0 added:

- **Natively, an atom's value substituted** (`_realRingByEquations`): the
  closed form's zero case, `(1 − r) · geomSum(r, 0) = 1 − r⁰` from
  `geomSum(r, 0) = 0`. No linear combination of the hypothesis reaches the
  product; `L − R = Σ cⱼ · (aⱼ − vⱼ)`, the cofactors found by dividing out
  each `aⱼ − vⱼ`, is a ring identity. What Lean's `simp_all` does.
- **Natively, `xⁿ ≥ 0` from `x ≥ 0`**, `n` symbolic: `rⁿ / (1 − r) ≥ 0`.
- **Natively, a sequence given as a function and taken at an index**,
  `(λ n ↦ geomSum(r, n))(n)`, as the steps leave it after `intro n` on
  `ConvergesTo(λ n ↦ …, L)`.
- **In Lean, a goal with a quotient** gets `field_simp; linarith`, and
  `rw [div_lt_iff₀ …]` (and `div_le`, `lt_div`, `le_div`) then `linarith`:
  `g = (1 − rⁿ) / (1 − r)` from `(1 − r) · g = 1 − rⁿ`, and `rⁿ / (1 − r)
  < ε` from `rⁿ < ε · (1 − r)`.
- **Native ℝ helpers** for the tactic proofs: `exists_pow_lt_of_lt_one`,
  `pow_le_pow_of_le_one`, `pow_nonneg`, `abs_of_nonneg`, `abs_div`,
  `abs_neg`, `pow_zero`, `mul_add`.

The diagnostics of 0.37.0 named each failing claim with its goal, which is
how these were found.

## Bounded sequences, and what 0.45.0 added

`maxAbs(u, n)` is the largest of `|u(0)|, …, |u(n − 1)|`, by recursion
with `max`, as `geomSum` is by recursion with `+`. Its lemma is an
induction, and the bound a case split on `n < N`. Natively, that took:

- `Nat.lt_succ_iff_lt_or_eq` in the snapshot, and `le_max_left` and
  `le_max_right` at ℝ (`ProofLang.Native.Real.atReal`: the plain names are
  ℕ's there);
- `max(a, b)` known to `linarith` to be at least both, and kept as the
  atom when `maxAbs(u, m + 1)` is definitionally equal to it;
- `¬ n < N` read as `n ≥ N` (and `¬ a ≤ b` as `b < a`), as `omega` reads
  it;
- any goal closed from contradictory ℕ hypotheses, one enough (`k < 0`);
- `k < m ∨ k = m` from `k < m + 1`, the case split's disjunction;
- a variable replaced by its equation in the goal (`k = m`), as `subst`;
- first-order unification of `?u ?k` against `u b`, so `apply
  le_maxAbs` (and `strategy search`) no longer depends on the order the
  statement declares its variables in.

## The automated module

```
proof geom_converges:
    have tends: Sequences.ConvergesTo(λ n ∈ ℕ ↦ r ^ n, 0)
        strategy search
    intro ε, hε
    have hd: 1 - r > 0
    have hpos: ε * (1 - r) > 0
    obtain N ∈ ℕ, hN: ∀ n ∈ ℕ: n ≥ N → |r ^ n - 0| < ε * (1 - r)
    use N
    intro n, hn
    have e: |r ^ n - 0| < ε * (1 - r)
    have c: (1 - r) * Sequences.geomSum(r, n) = 1 - r ^ n
        strategy search
    have closed: Sequences.geomSum(r, n) = (1 - r ^ n) / (1 - r)
    have q: (1 - r ^ n) / (1 - r) - 1 / (1 - r) = -(r ^ n / (1 - r))
    have ep: r ^ n < ε * (1 - r)
    have small: r ^ n / (1 - r) < ε
    have nonneg: r ^ n / (1 - r) ≥ 0
    strategy automatic
```

- **`tends`** and **`c`** cite the tactic module's `pow_tendsto_zero` and
  `geom_closed` (`strategy search`).
- **`closed`** clears the quotient against `c`; **`q`** is a field
  identity (0.39.0), its denominator positive by `hd`.
- **`ep`** takes the bound out of `|·|`; **`small`** and **`nonneg`**
  multiply out by `1 − r > 0`.
- The goal `|geomSum(r, n) − 1 / (1 − r)| < ε` is linear arithmetic over
  these.

## Limits

- A Cauchy sequence's full boundedness (by the larger of its first `N`
  terms' bound and `|u(N)| + 1`) needs a maximum over a finite range; the
  example proves the bound from `N` on.
- The geometric series for `−1 < r < 0` needs `|r|ⁿ → 0` and `|rⁿ| = |r|ⁿ`;
  the example takes `0 ≤ r < 1`.
- In the automated `geom_closed`, the `succ` case states `r ^ (k + 1) = r
  · r ^ k`: Lean's `linarith` reads `r ^ (k + 1)` (a symbolic exponent)
  as an atom apart from the monomial `r · r ^ k`.
