# Inequalities over ℝ: Lean 4 and ProofLang

Thirteen small theorems over the real numbers: three ring identities, four
linear inequalities, five nonlinear ones (squares and products), and a
calculation. Unlike [Euclid](../euclid/COMPARISON.md) and
[Euler](../euler/COMPARISON.md), nothing is imported from Mathlib here. The
example exists to exercise Lean's arithmetic tactics (`ring`, `linarith`,
`nlinarith`, `positivity`) and to measure how much of that work ProofLang
does without Lean.

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Inequalities.prooflang`](Inequalities.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean, and ProofLang's kernel without Lean: 13/13 each |
| [`InequalitiesAutomated.prooflang`](InequalitiesAutomated.prooflang) | the same statements, `strategy automatic` throughout, and (since 0.43.0) five comparisons with quotients | Lean, and ProofLang's kernel without Lean: 18/18 each |

`prooflang verify example/lean_to_prooflang/inequalities` verifies both
modules with Lean (31 of 31). `prooflang build … --native` proves the same
31 without Lean, and so does `verify --offline` from a certificate.

## Without Lean

| Version | Proved natively |
|---|---|
| v0.21.0 | 2 of 26 (the two `a * b > 0`, by Mathlib's `mul_pos`) |
| v0.22.0 | **26 of 26** |
| v0.43.0 | **31 of 31**, the five comparisons with quotients added |

What v0.22.0 added, in `lib/src/native/native_real.dart`:

- **`ring`** goes through the commutative-ring normaliser that Lean's
  `grind` uses (`Lean.Grind.CommRing`, part of Lean itself). Both sides
  are reified, the kernel evaluates their normal forms and finds them
  equal, then unfolds the reified terms back to the goal's sides.
- **`linarith`** proves a comparison by contradiction, as Mathlib's does.
  The negated goal joins the hypotheses, each read as `0 ≤ p` or `0 < p`.
  An exact simplex finds nonnegative coefficients under which the facts
  sum to a positive constant that the ring normaliser proves is zero.
- **`nlinarith`** adds the products of pairs of facts and the squares of
  the atoms, their sums and differences, then runs `linarith` again. Its
  hint terms (`sq_nonneg (a - b)`) become hypotheses.

Nothing in that search is trusted. The certificate only proposes
coefficients; the proof is built from small ℝ lemmas carried with their
proofs in the Mathlib snapshot, and the kernel checks every step.

## The two versions side by side

The statements read the same in both:

```lean
theorem two_mul_le_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]
```

```
theorem two_mul_le_add_sq(a, b ∈ ℝ): 2 * a * b ≤ a^2 + b^2

proof two_mul_le_add_sq:
    by: nlinarith [sq_nonneg (a - b)]
```

With Lean's tactics, ProofLang is no shorter than Lean: the proofs are the
same tactic calls. The automated module replaces each call with `strategy
automatic`. It spells out the square as a claim where Lean's `nlinarith`
needs one as a hint, because Lean's portfolio would not find it:

```
proof two_mul_le_add_sq:
    have square: (a - b)^2 ≥ 0
        strategy automatic
    strategy automatic
```

## Limits

- `ring` does not normalise division: `x / 2` is an atom to it. Since
  0.23.0, `linarith` knows `2 · (x / 2) = x`, so it proves `x / 2 + x / 2
  = x`.
- `sqrt` and other functions are atoms of the linear problem: facts
  about them must come from hypotheses or cited lemmas. Since 0.23.0, `|x|`
  elaborates natively, and `linarith` knows it bounds `x` and `-x` (see
  [the limits example](../limits/COMPARISON.md)).
- The nonlinear round multiplies at most six facts pairwise, and the
  normaliser expands powers up to the 12th.
