# Number theory over the integers: Lean 4 and ProofLang

Thirteen theorems about the integers, as a first number theory course
states them:

- **divisibility, with negatives:**
  - `a ∣ b → a ∣ −b`;
  - `a ∣ b` and `b ∣ c` give `a ∣ c`;
  - `a ∣ b` and `a ∣ c` give `a ∣ b·x + c·y`;
- **parity:**
  - every integer is even or odd;
  - even plus even is even;
  - odd times odd is odd;
  - `n² − n` is even;
- **Euclidean division:**
  - `b · (a / b) + a % b = a`;
  - `0 ≤ a % b < b` for `b > 0`;
- **congruences:** `a ≡ b (mod n)` is kept by `+`, by `·` and by powers;
- **Bézout's identity,** from Mathlib.

Parity and congruence are spelled out (`IsEven`, `IsOdd`, `Congruent`
as `n ∣ a − b`), not taken from Mathlib, as the analysis examples do for
limits and derivatives. The other examples are over ℕ (Euclid, Euler) or
ℝ (inequalities, limits, continuity, derivatives). This one is over ℤ,
where `/` and `%` are Euclidean (`0 ≤ a % b`) and `∣` unfolds to
`∃ c, b = a · c`.

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Integers.prooflang`](Integers.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (13/13), ProofLang's kernel without Lean (13/13), and `verify --offline` (13/13) |
| [`IntegersAutomated.prooflang`](IntegersAutomated.prooflang) | eleven of them again in ProofLang's structured steps (Bézout and `div_add_mod` stay cited; `congruent_pow` since 0.31.0, by an `induction` step) | Lean (11/11) and ProofLang's kernel without Lean (11/11) |

## Without Lean

| Version | Proved natively | Proved by Lean |
|---|---|---|
| v0.29.0 | 3 of 13 (the automated module did not compile) | 13 of 13 |
| v0.30.0 | **23 of 23** | **23 of 23** |
| v0.31.0 | **24 of 24** (`congruent_pow` by `induction`) | **24 of 24** |

v0.29.0 proved natively only `even_add`, `odd_mul` and `bezout`. Its
native elaborator had no `/`, `%` or `∣` at ℤ. And the automated module did
not compile: `use` could not give the witness of an `a ∣ b`, and a claim
could not be proved by steps of its own. What v0.30.0 added:

- **The language:**
  - `use` on a goal `a ∣ b` gives the `c` of `b = a · c`, as Lean's
    `refine ⟨c, ?_⟩` does. Before, it took only an `∃`.
  - A `have` may be proved by structured steps of its own (`use`,
    `obtain`, …, then a closing step), indented under it. In
    `even_or_odd`, each case proves `IsEven(n)` or `IsOdd(n)` this way.
- **Tactic blocks, natively:**
  - `/`, `%` and `∣` at ℤ, with Lean's instances.
  - Negation in terms (`⟨-k, …⟩`), and `left`/`right`.
- **`strategy automatic`, with Lean and natively:**
  - A variable with an equation (`b = a · k`) is replaced by it before
    `ring`. In Lean this is a new alternative, `subst_vars; ring`.
    Natively, each variable is rewritten once, through `congrArg`.
    `linarith` cannot do this: the products are its atoms.
  - Natively, an equation is proved as a combination of equations, with
    the coefficients found by exact Gaussian elimination. This is how
    `a + c − (b + d) = n · (k + m)` follows from `a − b = n · k` and
    `c − d = n · m`. Mathlib's `linarith` does this too, which the native
    ℤ closer could not.
  - Natively, `/` and `%` come with their facts: `b · (a / b) + a % b = a`,
    and `0 ≤ a % b < b` for a positive numeral `b`. So `n = 2 · (n / 2)`
    follows from `n % 2 = 0`, as Lean's `omega` has it.
  - Natively, `n % 2 = 0 ∨ n % 2 = 1` holds case by case, the bounds of
    `n % 2` splitting into its values.
  - Natively, `b ≠ 0` follows from `b > 0`.
- **`ring` over ℤ, natively:** it compares the normal forms as a `Bool`
  the kernel evaluates. `a · k · m = a · (k · m)` overflowed the stack
  before: the comparison unfolded both sides lazily.

## The automated module

```
proof square_sub_even:
    have parity: Integers.IsEven(n) ∨ Integers.IsOdd(n)
        strategy search
    cases h: Integers.IsEven(n) ∨ Integers.IsOdd(n)
        left:
            obtain k ∈ ℤ, hk: n = 2 * k
            use 2 * k^2 - k
            strategy automatic
        right:
            obtain k ∈ ℤ, hk: n = 2 * k + 1
            use 2 * k^2 + k
            strategy automatic
```

- **`parity`** is found by `strategy search`: it is the module's
  `even_or_odd`, which Integers.prooflang proves.
- **Each case** takes the witness `k` apart and gives a new one. The goal
  is then `n² − n = 2 · (2k² ± k)`, closed by replacing `n`.
- **`even_or_odd`** splits on `n % 2 = 0 ∨ n % 2 = 1` (proved by
  `strategy automatic`). In each case a claim proved by its own steps
  gives `IsEven(n)` or `IsOdd(n)` with the witness `n / 2`.
- **`dvd_trans`** replaces `c` by `b · m`, then `b` by `a · k`.
- **`congruent_add`** combines the two congruences' equations.

## The two versions side by side

```lean
def Congruent (n a b : ℤ) : Prop := n ∣ a - b

theorem congruent_add (n a b c d : ℤ) (h₁ : Congruent n a b) (h₂ : Congruent n c d) :
    Congruent n (a + c) (b + d) := by
  obtain ⟨k, hk⟩ := h₁
  obtain ⟨m, hm⟩ := h₂
  exact ⟨k + m, by linarith⟩
```

```
definition Congruent(n, a, b ∈ ℤ) → Prop:
    n ∣ a - b

proof congruent_add:
    obtain k ∈ ℤ, hk: a - b = n * k
    obtain m ∈ ℤ, hm: c - d = n * m
    use k + m
    strategy automatic
```

## Since 0.31.0: `congruent_pow` by induction

```
proof congruent_pow:
    induction k
        zero:
            use 0
            strategy automatic
        succ j, ih:
            have step: Integers.Congruent(n, a^j * a, b^j * b)
                strategy search
            have left: a^(j + 1) = a^j * a
            have right: b^(j + 1) = b^j * b
            strategy automatic
```

- **`step`** is `congruent_mul` at `a^j` and `a`, found by `strategy
  search`, with `ih` and `h` as its premises.
- **`left` and `right`** are no definitional equalities at ℤ: `Int.pow`
  is `Nat.pow` on the absolute value, not a recursion on the exponent.
  Natively, the ℤ ring rewrites `x^(e + 1)` by Init's `Int.pow_succ`.
- **The goal** is `step` once both powers are rewritten. Natively, all
  the equations in context are rewritten at once, then an assumption
  closes it. In Lean, the portfolio closes it. Without the two claims,
  neither does.

## Limits

- The case split covers one term with a few consecutive values
  (`n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2`). It is no decision procedure like
  `omega`: `n % 2 = 1 → n % 4 = 1 ∨ n % 4 = 3` needs Lean.
- The combination of equations uses integer coefficients only. `a = 1`
  from `2a = 2` needs Lean, or cancelling by hand.
- `use` on `a ∣ b` needs one side whose type shows: a variable, an
  operation on one, or a cast. Between two numerals (`2 ∣ 4`) it reports
  that the goal is no `∃`.
