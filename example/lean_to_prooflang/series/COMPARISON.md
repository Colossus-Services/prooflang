# Series over ℝ: Lean 4 and ProofLang

Seven theorems about finite sums of reals and the series they build, as a
first analysis course meets them:

- a telescoping sum, `∑ k < n, (a(k + 1) − a(k)) = a(n) − a(0)`;
- the geometric sum in closed form, `(1 − r) · ∑ k < n, rᵏ = 1 − rⁿ`;
- `∑ k < n, 1 / ((k + 1)(k + 2)) = 1 − 1 / (n + 1)`, and its limit 1;
- the partial sums of nonnegative terms increase;
- term by term, partial sums compare, and so the comparison test's bound:
  terms below terms whose partial sums are bounded have bounded partial
  sums (of any sign: with nonnegative terms, they also increase).

The sums are Mathlib's `Finset.sum` over `range(n)` (`∑ k ∈ range(n):
f(k)`); convergence is a ProofLang definition. The comparison test is
stated up to its bound: bounded increasing partial sums converge by the
reals' completeness, which the completeness example proves
(`monotone_converges`).

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Series.prooflang`](Series.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (7/7), ProofLang's kernel without Lean (7/7), and `verify --offline` (7/7) |
| [`SeriesAutomated.prooflang`](SeriesAutomated.prooflang) | four of them again, in structured steps | Lean (4/4) and ProofLang's kernel without Lean (4/4) |

## What the example tested, and what 0.46.0 added

The example was written for 0.46.0. On 0.45.0 none of the tactic
module's first five proofs ran natively (each `rw [Finset.sum_range_succ]`
or `simp` base case failed), and three of the automated module's claims
were not proved with Lean either.

- **The sums' lemmas at ℝ, natively.** `Finset.sum_range_succ`,
  `sum_range_zero`, `sum_le_sum` and `sum_nonneg` are generic over an
  `AddCommMonoid`, and the native tactics have no instance search: their
  ℝ instances are in the snapshot as `ProofLang.Native.Real.Finset.…`,
  which `rw [Finset.sum_range_succ]` finds under Mathlib's name.
- **A sum's equations for the closers.** A sum over `range 0` is 0, one
  over `range (m + 1)` the one over `range m` and the last term: facts of
  `linarith`, and values the ring closer substitutes, so `(1 − r) · ∑ k <
  0, rᵏ = 1 − r⁰` (a `simp` base case) and a structured step's `∑ k < m +
  1, f(k) = ∑ k < m, f(k) + f(m)` are proved.
- **Casts compared as the naturals** (`exact_mod_cast hn`): `(N : ℝ) ≤ n`
  from `n ≥ N`, by `Nat.cast_le`.
- **`apply`'s premises β-reduced.** `partial_le`'s premise `∀ k, ?a(k) ≤
  ?b(k)`, with `?a := λ k, a(k)`, was left as `(λ k, a(k)) k ≤ …`, which
  the prover's closers did not match to the hypothesis: `strategy search`
  then found no proof by `partial_le`.
- **In Lean, a sum's last term split off:** `strategy automatic` gets
  `simp only [Finset.sum_range_succ, Finset.sum_range_zero] at *` then
  `ring` or `linarith`, for a goal with a sum.

## The automated module

```
proof geom_sum:
    induction n
        zero:
            strategy automatic
        succ m, ih:
            have step: (∑ k ∈ range(m + 1): r ^ k) = (∑ k ∈ range(m): r ^ k) + r ^ m
            have expand: (1 - r) * (∑ k ∈ range(m + 1): r ^ k) = (1 - r) * (∑ k ∈ range(m): r ^ k) + (1 - r) * r ^ m
            have pw: r ^ (m + 1) = r * r ^ m
            strategy automatic
```

- **`step`** is `Finset.sum_range_succ`, which `strategy automatic` proves.
- **`expand`** multiplies it out: the closing step is then linear in the
  products, `ih` among them (an equation about `(1 − r) · ∑`, which no
  substitution of an atom reaches).
- **`pw`** splits the power, as the sequences example's `geom_closed`.

## Limits

- Sums over `range(n)` at ℝ only: another index set, or ℕ and ℤ sums,
  would each need their instances in the snapshot.
- `partial_fractions` needs its terms as a real sequence `u` with `u(k) =
  1 / ((k + 1)(k + 2))`: written inline, ProofLang would type the sum at ℕ,
  where `1 / …` is the naturals' division.
