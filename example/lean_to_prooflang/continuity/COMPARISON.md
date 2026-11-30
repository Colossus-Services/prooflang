# Continuity of real functions: Lean 4 and ProofLang

Six theorems about ε–δ continuity at a point, stated as a first analysis
course states them. A constant function, the identity and a linear
function are continuous. So are a sum and a composition of continuous
functions, and a function positive at a point is positive nearby.
Continuity is written out as `ContinuousAt(f, a)` instead of using
Mathlib's filters, as [the limits](../limits/COMPARISON.md) do for
convergence. The example covers what ε–δ proofs need beyond ε–N:

- a common δ, `min(δ₁, δ₂)`;
- `|m · (x − a)| = |m| · |x − a|`;
- a δ divided by a term that is not a constant, `ε / (|m| + 1)`.

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Continuity.prooflang`](Continuity.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (6/6), ProofLang's kernel without Lean (6/6), and `verify --offline` (6/6) |
| [`ContinuityAutomated.prooflang`](ContinuityAutomated.prooflang) | all six again in ProofLang's structured steps, and one lemma (the triangle inequality) | Lean (7/7) and ProofLang's kernel without Lean (7/7) |

## Without Lean

| Version | Proved natively | Proved by Lean |
|---|---|---|
| v0.26.0 | 9 of 13 | 11 of 13 |
| v0.27.0 | **13 of 13** | **13 of 13** |

In v0.26.0, the native tactics failed on both versions of
`linear_continuous` and of `add_continuous`, and Lean failed on two
automated proofs. What v0.27.0 added:

- **Tactic blocks:**
  - In Lean, a `by` term takes the rest of its line, `;` included.
    `have e : … := by rw [h x, h a]; ring` therefore runs `ring` inside the
    `have`, not as the block's next step. The native tactics used to split
    at the `;`.
  - `min` at ℝ (`Real.instMin`), with `lt_min`, `min_le_left` and
    `min_le_right` in the snapshot.
- **`linarith` and `positivity`, natively:**
  - `min(a, b)` is at most `a` and at most `b`.
  - `|p · q| = |p| · |q|`.
  - `d · (x / d) = x` for any `d` whose positivity follows from the facts
    (`|m| + 1 > 0` from `|m| ≥ 0`), not only for a positive constant. Such
    a proof does not expand a second non-constant denominator, so it
    cannot recurse.
  - Past the products' limit, `nlinarith` multiplies inequalities only,
    not the halves of an equation. Equations had pushed the facts past
    that limit, so no products were formed.
  - Atoms skip the kernel comparison when they cannot be equal (`f(x)` and
    `g(x)`, `|t|` and `min(u, v)`). This made the native build of this
    example about four times faster.
- **`strategy automatic`, in Lean:**
  - Before `linarith` runs, a bound on `|t|` is split by `abs_lt` or
    `abs_le` (with `refine`, so `ε > |t|` splits too), and `linarith` is given `|t| ≥ 0`, `t ≤ |t|` and `-|t| ≤ t`
    for each `|t|` in the hypotheses and the goal. Lean's `linarith` does
    not see into `|·|`; ProofLang's does.
  - `field_simp` is the last alternative, for `(|m| + 1) · (ε / (|m| +
    1)) = ε`.

## The automated module

```
proof add_continuous:
    intro ε, hε
    obtain δ₁ ∈ ℝ, p₁: δ₁ > 0, c₁: ∀ x ∈ ℝ: |x - a| < δ₁ → |f(x) - f(a)| < ε / 2
    obtain δ₂ ∈ ℝ, p₂: δ₂ > 0, c₂: ∀ x ∈ ℝ: |x - a| < δ₂ → |g(x) - g(a)| < ε / 2
    use min(δ₁, δ₂)
    split
        left:
            strategy automatic
        right:
            intro x, hx
            have m₁: min(δ₁, δ₂) ≤ δ₁
            ...
            have tri: |k(x) - k(a)| ≤ |f(x) - f(a)| + |g(x) - g(a)|
                strategy search
            strategy automatic
```

- **The shape of each proof.**
  1. `intro` takes ε and its premise.
  2. `obtain` takes the δ that a hypothesis gives, and its two facts by
     name: `δ₁ > 0` and the bound.
  3. `use` states the new δ.
  4. `split` separates the two parts of the `∧`: `δ > 0` on the left, the
     bound on the right.
- **The claims.** Each claim is `strategy automatic`, which applies a
  hypothesis or uses linear arithmetic.
- **Since 0.28.0,** `obtain` names the parts of an `∧` fact
  (`p₁: δ₁ > 0, c₁: …`), as Lean's `obtain ⟨δ₁, hδ₁, h₁⟩` does. In 0.27.0
  each part needed its own `have` claim. That was ten lines in
  `add_continuous`, `comp_continuous` and `positive_near`.
- **`linear_continuous`** follows the calc of the tactic version, as a
  `calc:` chain (since 0.29.0; one claim per line before). `|f(x) −
  f(a)|` becomes `|m · (x − a)|`, then splits by `abs_mul`. Each link is
  `strategy automatic`.
- **The lemma.** `strategy search` finds the module's `triangle` lemma,
  the one fact the module cites from Mathlib by name (`abs_add_le`).

## The two versions side by side

```lean
def ContinuousAt (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ x : ℝ, |x - a| < δ → |f x - f a| < ε
```

```
definition ContinuousAt(f: ℝ → ℝ, a ∈ ℝ) → Prop:
    ∀ ε ∈ ℝ: ε > 0 → ∃ δ ∈ ℝ: δ > 0 ∧ ∀ x ∈ ℝ: |x - a| < δ → |f(x) - f(a)| < ε
```

## Limits

- `obtain` takes an `∧` apart, but not an `∨` or a nested `∃`. Those need
  `cases` or a second `obtain`.
- A function is given by an equation (`h: ∀ x ∈ ℝ: f(x) = m * x + b`), not
  as a λ-term, so the statements do not depend on how definitions unfold.
