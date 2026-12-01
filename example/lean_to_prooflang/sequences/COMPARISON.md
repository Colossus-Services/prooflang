# Real sequences, Cauchy and geometric: Lean 4 and ProofLang

Five theorems about real sequences, as a first analysis course states
them:

- a convergent sequence is Cauchy;
- a Cauchy sequence is bounded from some index on;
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
| [`Sequences.prooflang`](Sequences.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (5/5), ProofLang's kernel without Lean (5/5), and `verify --offline` (5/5) |
| [`SequencesAutomated.prooflang`](SequencesAutomated.prooflang) | four of them again, in structured steps | Lean (4/4) and ProofLang's kernel without Lean (4/4) |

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
