# Proofs by induction: Lean 4 and ProofLang

Six theorems proved by induction on a natural number, as a first course
proves them:

- **sums defined by recursion:**
  - `2 · (0 + 1 + … + n) = n · (n + 1)` (Gauss);
  - `1 + 3 + … + (2n − 1) = n²`;
  - `6 · (1² + … + n²) = n · (n + 1) · (2n + 1)`;
  - `1 + 2 + … + 2ⁿ⁻¹ + 1 = 2ⁿ`;
- **a bound:** `n < 2ⁿ`;
- **Bernoulli's inequality:** `1 + n·x ≤ (1 + x)ⁿ` for real `x ≥ −1`.

Each sum is a ProofLang definition by `match`, as in Lean. The other
examples proved by induction in Lean tactic blocks only (Euclid's
`factorial_pos` and `dvd_factorial`). Here every theorem is also proved by
ProofLang's own `induction` step, new in 0.31.0.

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Sums.prooflang`](Sums.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (6/6), ProofLang's kernel without Lean (6/6), and `verify --offline` (6/6) |
| [`SumsAutomated.prooflang`](SumsAutomated.prooflang) | all six again, each by an `induction` step | Lean (6/6) and ProofLang's kernel without Lean (6/6) |

## Without Lean

| Version | Proved natively | Proved by Lean |
|---|---|---|
| v0.30.0 | 5 of 6 (the automated module did not parse) | 6 of 6 |
| v0.31.0 | **12 of 12** | **12 of 12** |

v0.30.0 ran the tactic blocks natively except Bernoulli's: it had no
`push_cast`. It had no `induction` step at all. What v0.31.0 added:

- **The language:** `induction n`, a closing step with a `zero:` and a
  `succ k, ih:` block (see below).
- **Natively:**
  - `induction n` is `Nat.rec`, its motive the goal as a function of `n`.
  - `push_cast` moves casts ℕ → ℝ to the leaves (`↑(k + 1)` to `↑k + 1`),
    by ℝ helpers of Mathlib's `Nat.cast_succ`, `Nat.cast_add`, … At ℝ
    these are no definitional equalities.
  - `mul_le_mul_of_nonneg_right` at ℝ, by Mathlib's name.
- **The same release** proves the integers example's `congruent_pow` by
  an `induction` step too ([COMPARISON.md](../integers/COMPARISON.md)).

## The automated module

```
proof gauss:
    induction n
        zero:
            strategy automatic
        succ k, ih:
            have step: Sums.sum(k + 1) = Sums.sum(k) + (k + 1)
            strategy automatic
```

- **`zero:`** proves the goal at `n = 0`: `2 · sum(0) = 0 · (0 + 1)`, by
  computation.
- **`succ k, ih:`** proves it at `n = k + 1`, with `ih: 2 · sum(k) = k ·
  (k + 1)` in context.
- **`step`** is the definition's second equation, which `strategy
  automatic` proves by unfolding `sum`. The goal then follows from `ih`
  and `step` by linear arithmetic over the monomials.

Bernoulli's inequality needs more claims:

```
proof bernoulli:
    induction n
        zero:
            strategy automatic
        succ k, ih:
            have power: (1 + x)^(k + 1) = (1 + x)^k * (1 + x)
            have positive: 0 ≤ 1 + x
            have product: (1 + k * x) * (1 + x) ≤ (1 + x)^k * (1 + x)
                by: exact mul_le_mul_of_nonneg_right ih positive
            have square: 0 ≤ k * x^2
            strategy automatic
```

- **The cast.** The goal has `n` cast to ℝ (`n * x`). In the `succ` case
  ProofLang states it as `(↑k + 1) * x`, the cast at the leaves, so `ih`'s
  `↑k` and the goal's are the same term. Lean's `induction` states
  `↑(k + 1) * x`, so the generated Lean begins the case with `simp only
  [Nat.cast_succ]`, which moves exactly those casts.
  Natively, the case's proof is carried over by `Nat.cast_succ`.
- **`product`** is `ih` times `1 + x ≥ 0`. With `square` (`k·x² ≥ 0`), the
  goal is linear in the products, as on paper: `(1 + x)^(k+1) ≥ (1 +
  kx)(1 + x) = 1 + (k + 1)x + kx² ≥ 1 + (k + 1)x`.

## The two versions side by side

```lean
theorem gauss (n : ℕ) : 2 * sum n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sum]
    rw [mul_add, ih]
    ring
```

```
proof gauss:
    induction n
        zero:
            strategy automatic
        succ k, ih:
            have step: Sums.sum(k + 1) = Sums.sum(k) + (k + 1)
            strategy automatic
```

## Limits

- Induction on a natural number only, with one `succ` case: no strong
  induction (`Nat.strongRecOn`, as Euclid's `exists_prime_factor` needs),
  and no induction on other inductive types.
- No hypothesis may mention the induction variable. Lean would move it
  into the goal. State it in the goal (`P → Q`) instead.
- A power `x^(k + 1)` is `x^k · x` to the native ring at ℕ (by
  unfolding), ℤ (Init's `Int.pow_succ`) and, since 0.32.0, ℝ (Mathlib's
  `pow_succ`), and to the ℕ linear closers. So v0.32.0 dropped the
  `power` claims of `geometric_sum` and `lt_two_pow`. Bernoulli's stays,
  proved by `strategy automatic` (v0.31.0 cited `pow_succ`): its goal is
  an inequality, and the ℝ linear closers read `(1 + x)^(k + 1)` as an
  atom.
