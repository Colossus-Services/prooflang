# Limits of real sequences: Lean 4 and ProofLang

Six theorems about ε–N limits, stated the way a first analysis course
states them: a constant sequence converges, a sum converges to the sum,
limits are unique, a convergent sequence is eventually bounded, the squeeze
theorem, and 1/(n+1) → 0. Convergence is spelled out
(`ConvergesTo(u, L)`) rather than taken from Mathlib's filters. As with
[the inequalities](../inequalities/COMPARISON.md), no theorem is imported
with `import-lean`; the module only imports the Mathlib module that gives
ℝ its `Archimedean` instance, for `exists_nat_gt`. The example exercises what real-analysis proofs need past the first page:
`|x|`, casts from ℕ to ℝ, `max`, `ε / 2`, and division by `n + 1`.

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Limits.prooflang`](Limits.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (6/6), ProofLang's kernel without Lean (6/6), and `verify --offline` (6/6) |

## Without Lean

| Version | Proved natively |
|---|---|
| v0.22.0 | 0 of 6 (neither `|x|` nor the cast in `1 / (↑n + 1)` elaborated natively) |
| v0.23.0 | **6 of 6** |

What v0.23.0 added:

- **Statements:** `|x|` and the casts ℕ → ℝ, ℕ → ℤ, ℤ → ℝ elaborate as
  Lean writes them. The certificate's terms read back to the same
  ProofLang, so the statements link by hash.
- **Terms in tactic blocks:**
  - `|t|`, `(t : ℝ)` and `ℕ`/`ℤ`/`ℝ` as written;
  - the cast Lean's `binop%` inserts in `(N : ℝ) ≤ n`;
  - `max` (Lean's `export Max (max)`);
  - `refine ⟨N, fun n hn => ?_⟩`, a hole under binders, which becomes a
    goal with `n` and `hn` in context, as in Lean.
- **Mathlib's names at ℝ:** `abs_lt`, `abs_sub_comm`, `div_lt_iff₀`,
  `exists_nat_gt`, `le_max_left` and the rest each have an ℝ (or ℕ) fact in
  the snapshot under the same name. A Mathlib lemma whose instance
  arguments the native tactics cannot synthesize gives way to it, also in
  `rw [abs_lt]` and `rw [abs_of_pos h]`.
- **`linarith`:**
  - It knows what it cannot see into: a cast is nonnegative, `|t|` bounds
    `t` and `-t`, and `d · (x / d) = x` for a positive constant `d`, so
    `ε / 2` is `½·ε`.
  - `positivity` on `1 / (↑n + 1)` goes through `div_pos`.
  - `ring_nf` proves `|A| = |B|` from the ring identity `A = B`.

## The two versions side by side

The proofs are the same tactic calls in both. The statement reads closer
to the course in ProofLang:

```lean
def ConvergesTo (u : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |u n - L| < ε
```

```
definition ConvergesTo(u: ℕ → ℝ, L ∈ ℝ) → Prop:
    ∀ ε ∈ ℝ: ε > 0 → ∃ N ∈ ℕ: ∀ n ∈ ℕ: n ≥ N → |u(n) - L| < ε
```

## Casts, as Lean inserts them

`u(n) = 1 / (n + 1)` with `n ∈ ℕ` is real division, `1 / (↑n + 1)`: the
equation is one arithmetic tree whose largest number type is ℝ, and the
cast goes on the leaf `n`, as Lean's `binop%` puts it (since 0.24.0).

Until 0.23.0, ProofLang cast the whole operand instead: `↑(1 / (n + 1))`,
natural division cast afterwards, which is 0 for every `n ≥ 1`. Lean caught
it on this example (`div_lt_iff₀` found nothing to rewrite), and the
statement had to write `1 / ((n: ℝ) + 1)`. Natural division under a cast
now takes an explicit ascription, `(1 / (n + 1) : ℕ)`.

## Limits

- `max` in a statement (not a tactic) is not yet elaborated natively.
- Division by anything but a positive constant is an atom to `linarith`;
  `div_lt_iff₀` and its relatives must be cited, as here.
- There is no automated module: ProofLang's structured proofs have no way
  yet to name a witness taken from a hypothesis (`obtain ⟨N, hN⟩ := …`), so
  every proof here is a tactic block.
