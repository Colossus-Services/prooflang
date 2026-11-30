# Strong induction: Lean 4 and ProofLang

Five theorems, four of them by **strong induction**, with the hypothesis
at every smaller number:

- `fib(n) ≥ 1` for `n ≥ 1`;
- `fib(n) < 2ⁿ`: the recursion reaches two steps back, so the step uses
  the hypothesis at `n − 2` and `n − 1`;
- `fib(0) + … + fib(n) + 1 = fib(n + 2)`, by ordinary induction;
- every `n ≥ 1` is `2ᵏ · m` with `m` odd: `n` itself if it is odd, else
  twice the odd part of `n / 2` (since 0.33.0);
- every `m ≥ 2` has a prime factor: itself if it is prime, else a prime
  factor of a smaller divisor. Mathlib has this as
  `Nat.exists_prime_and_dvd`; here it is proved without it.

`fib` is defined by `match` with three arms, `0 ↦ 0`, `1 ↦ 1` and `k + 2 ↦
fib(k) + fib(k + 1)`, as in Lean. `Prime` is the textbook definition, as
in [the Euclid example](../euclid/COMPARISON.md).

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Recursion.prooflang`](Recursion.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (5/5), ProofLang's kernel without Lean (5/5), and `verify --offline` (5/5) |
| [`RecursionAutomated.prooflang`](RecursionAutomated.prooflang) | all five again in ProofLang's structured steps: `induction n strong, ih:`, and `cases n:` on a number's shape | Lean (5/5) and ProofLang's kernel without Lean (5/5) |

## Without Lean

| Version | Proved natively | Proved by Lean |
|---|---|---|
| v0.31.0 | 1 of 4 (`prime_factor`; the automated module did not parse) | 4 of 4 |
| v0.32.0 | **8 of 8** | **8 of 8** |
| v0.33.0 | **10 of 10** (`odd_part` added) | **10 of 10** |

v0.31.0 could not compile `fib` natively: it took only `match` arms `0`
and `k + 1`. So everything about `fib` needed Lean, and so did offline
verification, which links the certificate's `fib` to ProofLang's. The
tactic `prime_factor` ran natively already (Euclid's tactics, on
`Nat.strongRecOn`). What v0.32.0 added:

- **The language:** `induction n strong, ih:`, a closing step with one
  block, `ih` the goal at every `k < n` (see below).
- **Definitions:** a `match` on ℕ with arms `0`, …, `c − 1` and `k + c`
  compiles natively, by a window of `c` values (`fib` keeps `(fib(k),
  fib(k + 1))`), so `fib(k + 2) = fib(k) + fib(k + 1)` holds by unfolding.
  Offline, Lean's compilation of it is linked to ProofLang's by a proof
  over the windows.
- **Natively, over ℕ:**
  - linear arithmetic combines any number of facts, the coefficients
    found by the exact simplex (Fibonacci's bound needs four);
  - `a − b + b = a` where `b ≤ a` follows, so `use n − 2` works;
  - `a ≠ b` hypotheses split into `a < b` and `a > b`, as `omega` does;
  - `t = c₀ ∨ … ∨ t = cₙ` case by case from bounds on `t`, as over ℤ;
  - `a < b ∨ a ≥ b`, and `P ∨ ¬P`;
  - `b^(x + c)` is `b^c · b^x`, and a variable replaced by its equation
    leaves an identity by unfolding (`fib(0) = 0` once `n = 0`).
- **Native tactics:** `obtain p : T := t`, and projections in a chain
  (`hd.2.1`).
- **`strategy automatic` in Lean:** `exact Classical.em _` for a goal `P ∨
  ¬P`, which nothing else in the portfolio proves for a defined `P`.

What v0.33.0 added:

- **The language:** `cases n:`, a closing step with one block per shape
  of a natural number: `0:`, …, `c − 1:`, then `k + c:` (see below).
- **Natively:**
  - `/` and `%` over ℕ with their facts, `b · (a / b) + a % b = a` and `a
    % b < b`, as over ℤ since 0.30.0;
  - `L ≤ R` over ℕ by contradiction: `n / 2 ≥ 1` from `n ≥ 1` and `n % 2
    = 0` needs the integers, and `n / 2 ≤ 0` is what the rational simplex
    refutes;
  - the tactic `match n with | 0 => … | k + c => …`.
- **`strategy automatic` in Lean:** `decide` last, for a goal that
  mentions no variable (`fib(1) < 2^1`).

## The automated module

```
proof fib_lt:
    induction n strong, ih:
        cases n:
            0:
                strategy automatic
            1:
                strategy automatic
            k + 2:
                have a: Recursion.fib(k) < 2^k
                have b: Recursion.fib(k + 1) < 2^(k + 1)
                have step: Recursion.fib(k + 2) = Recursion.fib(k) + Recursion.fib(k + 1)
                have power: 2^(k + 2) = 4 * 2^k
                strategy automatic
```

- **`ih`** is `∀ j ∈ ℕ: j < n → fib(j) < 2^j`. `cases n:` replaces `n`
  in it too: in the last case it is about `j < k + 2`, and `a` and `b`
  apply it at `k` and `k + 1`.
- **`step`** is `fib`'s definition, by unfolding.
- **The goal** is a linear combination of `a`, `b`, `step` and `power`:
  `fib(k + 2) = fib(k) + fib(k + 1) < 2^k + 2 · 2^k ≤ 4 · 2^k`.

In v0.32.0 the same proof split on `n < 2 ∨ n ≥ 2` and named `k` with an
`∃`: `fib_pos` went from 20 lines to 13 with `cases n:`, and `fib_lt`
from 24 to 13.

A hypothesis that mentions `n` is generalized, as Lean's `induction` does:

```
theorem prime_factor:
    given:
        m ∈ ℕ
        m ≥ 2
    prove:
        ∃ p ∈ ℕ: Recursion.Prime(p) ∧ p ∣ m

proof prime_factor:
    induction m strong, ih:              -- ih: ∀ k: k < m → k ≥ 2 → ∃ p …
        …
                have factor: ∃ p ∈ ℕ: Recursion.Prime(p) ∧ p ∣ d
```

`factor` is `ih` at the divisor `d`, with `d < m` and `d ≥ 2` as its
premises. The step that finds `d` from `¬Prime(m)` (classical logic over
the definition) stays a Lean tactic block, run natively.

## The two versions side by side

```lean
theorem fib_pos (n : ℕ) (h : n ≥ 1) : fib n ≥ 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_or_ge n 3 with hn | hn
    · obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
      · decide
      · decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have := ih (k + 2) (by omega) (by omega)
      show fib (k + 1) + fib (k + 2) ≥ 1
      omega
```

```
proof fib_pos:
    induction n strong, ih:
        cases n:
            0:
                strategy automatic
            1:
                strategy automatic
            2:
                strategy automatic
            k + 3:
                have before: Recursion.fib(k + 2) ≥ 1
                have step: Recursion.fib(k + 3) = Recursion.fib(k + 1) + Recursion.fib(k + 2)
                strategy automatic
```

The case `0:` holds because `h` there is `0 ≥ 1`.

## Limits

- `cases n:` refuses a goal that casts `n` to another number type: use
  `induction`, whose `succ` case handles the cast.
- The baseline keeps `rcases` and `obtain … : T := …`. The native tactics
  run `match n with` since 0.33.0, but only with the shapes `0`, …, `k +
  c` and one discriminant.
- A course-of-values `match` reaches at most 4 steps back, and its result
  type must not depend on the parameters.
- Only hypotheses are generalized: a variable whose type mentions `n`
  still makes `induction` and `cases n:` an error.
- [The Euclid example](../euclid/COMPARISON.md) keeps its one-line
  citation of `Nat.exists_prime_and_dvd`: this proof is about 30 lines
  longer, and that module is about brevity.
