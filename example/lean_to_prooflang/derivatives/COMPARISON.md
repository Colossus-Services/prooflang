# Derivatives of real functions: Lean 4 and ProofLang

Six theorems about derivatives at a point, defined by ε–δ difference
quotients as a first analysis course defines them:

- a constant has derivative 0;
- the identity has derivative 1;
- `m·x + b` has derivative `m`;
- `x²` has derivative `2a`;
- a sum has the sum of the derivatives;
- `c·f` has derivative `c·d`.

The derivative is spelled out as `HasDerivative(f, d, a)`, not taken from
Mathlib's filters, as [the continuity example](../continuity/COMPARISON.md)
does for continuity. What is new here: each quotient divides by `x − a`,
which is only known to be nonzero (`0 < |x − a|`), not positive.

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Derivatives.prooflang`](Derivatives.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (6/6), ProofLang's kernel without Lean (6/6), and `verify --offline` (6/6) |
| [`DerivativesAutomated.prooflang`](DerivativesAutomated.prooflang) | all six again in ProofLang's structured steps, and two lemmas (`x − a ≠ 0` from `0 < |x − a|`, and the triangle inequality) | Lean (8/8) and ProofLang's kernel without Lean (8/8) |

## Without Lean

| Version | Proved natively | Proved by Lean |
|---|---|---|
| v0.28.0 | 2 of 14 | 10 of 14 |
| v0.29.0 | **14 of 14** | **14 of 14** |

v0.28.0 proved natively only the two lemmas. With Lean, it failed on four
automated proofs. What v0.29.0 added:

- **Tactic blocks, natively:**
  - `zero_div` and `div_self` at ℝ, for `rw`.
  - `field_simp` on a goal `n / d = r` leaves `n = r · d` for the `ring`
    after it, taking `d ≠ 0` from a hypothesis, as Lean's does. On any
    other goal it is the prover, as before.
  - `ring` reads `p / d` as `p · d⁻¹`, as Mathlib's does, so
    `(u − v) / d = u / d − v / d`. At ℝ this is no definitional equality,
    so the rewrite is proved (`div_eq_mul_inv` and congruences). A numeral
    denominator (`ε / 2`) stays an atom, as before.
- **`strategy automatic`, with Lean and natively:**
  - A function given by a hypothesis `hk: ∀ x ∈ ℝ: k(x) = f(x) + g(x)` is
    rewritten by it before `ring`. In Lean this is a new alternative,
    `simp only [hk, …] <;> ring`. Natively, `k` is replaced through
    `funext hk`. `linarith` cannot do this under a quotient: it would have
    to multiply `hk` by `(x − a)⁻¹`.
  - Natively, a quotient `n / d = r` with `d ≠ 0` in context is cleared to
    `n = r · d`, which the other closers prove. Lean's `field_simp`
    alternative does the same.
  - Natively, `|A| = |B|` follows from a hypothesis `A = B` (congruence).
  - Natively, `nlinarith`, past its limit of six facts to multiply, picks
    the inequalities that share the most atoms with the goal. Before, it
    took the latest six. `scalar_deriv` needs `|c| + 1 > 0`, stated early,
    times the bound stated late.

## The automated module

```
proof linear_deriv:
    intro ε, hε
    use 1
    split
        left:
            strategy automatic
        right:
            intro x, hx
            have near: 0 < |x - a|
            have ne: x - a ≠ 0
                strategy search
            have diff: f(x) - f(a) = m * (x - a)
            have quotient: (f(x) - f(a)) / (x - a) = m
            strategy automatic
```

- **`near`** is a part of the premise `hx: 0 < |x − a| ∧ |x − a| < 1`,
  taken by `strategy automatic`.
- **`ne`** is found by `strategy search`: the module's `nonzero` lemma
  cites Mathlib's `abs_pos`.
- **`diff`** follows from `h` by rewriting `f` (new in 0.29.0); 0.28.0
  needed the claims `f(x) = m·x + b` and `f(a) = m·a + b` first.
- **`quotient`** clears the denominator with `ne` and uses `diff`.
- **`add_deriv`** splits the sum's quotient in one claim, proved by `hk`
  and `ring`, then uses the module's `triangle` lemma.
- **`scalar_deriv`** follows `linear_continuous` from the continuity
  example: `|c·Q| = |c|·|Q|`, then a bound by `(|c| + 1)·|Q|` and the
  quotient `ε / (|c| + 1)`.

The same release rewrites [the continuity example](../continuity/COMPARISON.md)'s
automated `linear_continuous` as a `calc:` chain, one link per line of
the paper proof.

## The two versions side by side

```lean
def HasDerivative (f : ℝ → ℝ) (d a : ℝ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧
    ∀ x : ℝ, 0 < |x - a| ∧ |x - a| < δ → |(f x - f a) / (x - a) - d| < ε
```

```
definition HasDerivative(f: ℝ → ℝ, d, a ∈ ℝ) → Prop:
    ∀ ε ∈ ℝ: ε > 0 → ∃ δ ∈ ℝ: δ > 0 ∧
        ∀ x ∈ ℝ: 0 < |x - a| ∧ |x - a| < δ → |(f(x) - f(a)) / (x - a) - d| < ε
```

## Limits

- `x − a ≠ 0` from `0 < |x − a|` is still a cited Mathlib lemma
  (`abs_pos`). Linear arithmetic cannot see that `|t| = 0` when `t = 0`.
- Only goals with a quotient as one whole side are cleared (`n / d = r`).
  A quotient deeper inside an equation goes through `ring`'s `d⁻¹` atom,
  which knows no `d · d⁻¹ = 1`.
- A defining equation is rewritten only before a ring identity, not
  before linear arithmetic. The continuity example's `|f(x) − f(a)| < ε`
  goals still state `f(x) = c` as claims.
