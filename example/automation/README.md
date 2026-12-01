# Automation benchmark

How much each proof strategy closes on its own: one module per strategy,
each holding obligations the strategy should close and a few true
statements it should not (so a rate has a denominator, and an improvement
shows up).

`test/lean/automation_benchmark_test.dart` builds this directory from
scratch (no stored search scripts) with Lean 4.36.0 + Mathlib v4.36.0. It
pins the **exact set** of obligations each strategy closes, so a
regression on one obligation cannot hide behind an improvement on another.
It also checks this table, so the numbers below are the measured ones.
Moving a row is deliberate: update the test's pins and this table together.

| Strategy | Module | Closed | Total | Rate | Native (no Lean) |
|---|---|---|---|---|---|
| `automatic` | `Automatic.prooflang` | 10 | 12 | 83% | 12 |
| `induction(on = x)` | `Induction.prooflang` | 8 | 9 | 89% | 9 |
| `simplify` / `rewrite` | `Simplify.prooflang` | 8 | 9 | 89% | 9 |
| `search(depth, timeout)` | `Search.prooflang` | 10 | 11 | 91% | 11 |

`Support.prooflang` holds the definitions and helper lemmas, proved by
explicit tactics. It is not a strategy benchmark.

**Native** is `prooflang build --native`. ProofLang proves the obligation
itself, with no Lean installed: each proof is checked by ProofLang's kernel
and its statement linked back by hash (`doc/independent_verification.md`).
`test/native/native_benchmark_test.dart` pins those sets too.
- **Native proofs:**
  - literal arithmetic and `decide`;
  - linear arithmetic over ℕ (Init's `Nat.Internal.Linear`) and over ℤ
    (Init's `Int.Internal.Linear`, `grind`'s engine);
  - ring identities over ℕ (Init's `Nat.Internal.SOM`) and over ℤ
    (`grind`'s ring engine, `Lean.Grind.CommRing`);
  - ℝ, through a second snapshot with Mathlib's `Real`: facts such as
    `0 ≤ x^2`, `0 ≤ x·y` and transitivity of `≤`, instantiated at ℝ by
    Lean once (`lib/src/native/NativeReal.lean`) and applied by matching;
  - linear combinations of hypotheses, checked by either, also over
    polynomials (each side normalised to a sum of monomials);
  - `∧`, `∨` and `∃`;
  - divisibility (`a ∣ b`), with witnesses found by polynomial division or
    from a divisibility hypothesis, and substitution of an equation
    hypothesis into the goal;
  - case analysis on a remainder (`n = n % d + d·(n / d)`, one case per
    remainder) for a divisibility by a small numeral;
  - `Init` lemmas applied by first-order matching (`Nat.le_of_dvd`,
    `Nat.dvd_trans`, …), their premises closed or found among the
    hypotheses;
  - induction on ℕ and on the project's inductive types (`Tree`), with
    congruence on constructors;
  - for `strategy search` (since 0.50.0), the Mathlib snapshot's theorems
    found by the shape of their conclusion, as Lean's `exact?` finds them
    in the imports: `Nat.totient_prime`, `Nat.Prime.two_le`, and
    `Nat.coprime_comm` (an `↔`, by its direction).

  All of these also work over the project's own definitions and types,
  recursive ones included. That is how the `gauss`, `sum_odd`, `pow2` and
  `Tree` induction steps close.
- **Nothing needs Lean:** all 44 obligations are proved natively, the
  `Support` lemmas' `by:` blocks included (since 0.17.0 a subset of
  Lean's tactics runs natively: `lib/src/native/native_tactics.dart`).

Native proving closes five obligations Lean's strategies leave open:
- `pow2_ge_square` and `pow2_ge_square_search`. Their step
  `(k+5)^2 ≤ 2·pow2(k+4)` follows from the hypothesis `(k+4)^2 ≤
  pow2(k+4)`, times 2, once both are normalised to polynomials.
- `two_dvd_consecutive`, `2 ∣ n·(n+1)`, by induction. The step's witness
  is the hypothesis's plus `n + 1`, since `(n+1)(n+2) − n(n+1) = 2(n+1)`.
- `six_dvd_three_consecutive`, `6 ∣ n(n+1)(n+2)`, by cases on `n % 6`:
  each case, such as `(6q+1)(6q+2)(6q+3)`, is a polynomial with every
  coefficient divisible by 6.
- `le_of_dvd_pos`, by `Init`'s `Nat.le_of_dvd`, its premises the
  hypotheses.

What stays open, and why:

- **`automatic`**: `six_dvd_three_consecutive` and `le_of_dvd_pos` need a
  number-theory lemma that no portfolio tactic finds.
- **`induction`**: `pow2_ge_square` holds only from 4 on, so plain
  induction from 0 cannot carry the hypothesis.
- **`simplify`**: `two_dvd_consecutive` is a parity fact that no rewrite
  with these lemmas exposes.
- **`search`**: `pow2_ge_square_search` is out of reach within depth 2 and
  5 s.

What the search found (and stored for replay) includes
`simp_all [dvd_mul_of]` for `dvd_mul_succ`. That lemma came from the
shape index: its conclusion `?a ∣ ?b * ?c` matches the goal, and its
hypothesis is in the context.

Run it locally with:

```
dart test test/lean/automation_benchmark_test.dart
```
