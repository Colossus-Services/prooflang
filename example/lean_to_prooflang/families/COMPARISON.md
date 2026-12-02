# Indexed families: Lean 4 and ProofLang

Eight theorems about types that carry a value in their type (*indexed
families*):

- **vectors** (`Vec(α, n)`: `nil` of length 0, `cons(x, xs)` of length
  `n + 1`):
  - counting a vector's elements gives the length in its type;
  - if every element is at most `b`, the sum is at most `n · b`;
  - a written-out vector, `cons(5, cons(7, nil))`, has length 2 (since
    0.54.0);
  - the first element of `cons(x, xs)`, by `head` on a vector of length
    `n + 1` (since 0.54.0);
  - a vector of length 1 is one element (since 0.54.0, by `cases`);
- **predicates defined by rules**:
  - the order `Le(a, b)` (`a ≤ a`, and `a ≤ m` gives `a ≤ m + 1`) is
    ℕ's `≤`, and gives `a ≤ b + c`;
  - an even number (`0`, and `n + 2` from `n`) is not 1.

The functions on vectors (`length`, `total`, `allBelow`) are ProofLang
definitions by `match`, as in Lean. The trees example has types without
indices; here the induction on a vector generalizes its length, and the
induction on a rule's derivation its index.

## The versions

| File | What it is | Checked by |
|---|---|---|
| [`Baseline.lean`](Baseline.lean) | the theorems in plain Lean 4 with Mathlib | compiles, standard axioms only |
| [`Families.prooflang`](Families.prooflang) | the same statements in ProofLang, with the baseline's tactic proofs word for word | Lean (8/8), ProofLang's kernel without Lean (8/8), and `verify --offline` (8/8) |
| [`FamiliesAutomated.prooflang`](FamiliesAutomated.prooflang) | seven again, by `strategy induction` or `strategy automatic` | Lean (7/7), ProofLang's kernel without Lean (7/7), and `verify --offline` (7/7) |

## Without Lean

| Version | Proved natively | Proved by Lean |
|---|---|---|
| v0.47.0 | 0 of 10 | 10 of 10 |
| v0.48.0 | **10 of 10** | **10 of 10** |
| v0.54.0 | **15 of 15** | **15 of 15** |

What v0.54.0 added:
- **Inference:** a numeral's type unified with an implicit type argument
  defaults to ℕ through it (`cons(5, nil)`'s `α`), and closed arithmetic
  is its value (`0 + 1` is `1`), so a written-out vector's lengths and
  element type are known before Lean.
- **Definitions:** a `match` at an index of its own (`head` on `Vec(ℕ, n
  + 1)`) compiles to the recursor with the index equation carried through
  the cases; `nil`, whose index cannot be `n + 1`, is closed by
  `Nat.noConfusion`. Offline, Lean's compilation (a matcher over
  `casesOn`) is proved equal to it: the impossible case by
  `Nat.noConfusion`, the other by injecting `m + 1 = n + 1` and `Eq.rec`.
- **Tactics:** `cases v with | c names => …` and `cases v` on a project
  type, at a numeral index too: a constructor whose index cannot be it is
  no case, and `cons`'s `m + 1 = 1` fixes `m := 0`.

v0.47.0 compiled indexed families natively, and checked theorems that
only compared their values, but nothing over them:
- a `match` on a vector was left to Lean, so `length`, `total` and
  `allBelow` did not compile, nor did any statement using them;
- the prover's induction refused an indexed type, so `Le` and `Even`
  derivations were not induction variables.

What v0.48.0 added:
- **Definitions:** a `match` on an indexed family compiles to its
  recursor. The motive generalizes the indices, so the result type must
  be the same at every index (`ℕ`, `Prop`; not `Vec(α, n + m)`). A
  constructor's implicit fields (`cons`'s `n`) are bound though the arm
  does not name them.
- **Induction:** on a value of an indexed family whose indices are
  variables (`v: Vec(α, n)`, `h: Le(a, b)`), the motive generalizes them.
  Each case takes its constructor's indices (`0`, `m + 1`) and each
  induction hypothesis its field's. A second attempt keeps the binders
  that do not depend on the variable fixed, as Lean's `induction` does:
  `total_le`'s `b` stays, so its induction hypothesis is the implication
  `allBelow(xs, b) → total(xs) ≤ k · b`, applied by modus ponens.
- **Facts:** a hypothesis whose definition computes to a conjunction
  (`allBelow(cons(x, xs), b)` is `x ≤ b ∧ allBelow(xs, b)`) gives its
  parts, and a definition that computes to a literal (`total(nil)` is 0)
  is that number in arithmetic.
- **Linking:** a statement with implicit binders (`{n ∈ ℕ}`) links by
  hash, native or Lean-made. Lean's compilation of `length` (`brecOn`)
  is proved equal to the native one, index by index, so `verify
  --offline` is strict here too.

In v0.48.0 the native tactics did not run `induction … with` on an
indexed family, and the tactic module's five proofs were found by the
prover from their statements instead. Since v0.49.0 they run as written:
the indices generalized, the hypotheses on the vector reverted with it,
and `cons`'s implicit `n` left unnamed, as in Lean's `| cons x xs ih`.
The finishing tactics (`omega`, `decide`) go to the prover, as they
always do.

## The two versions side by side

```lean
theorem total_le {n : ℕ} (v : Vec ℕ n) (b : ℕ) (h : allBelow v b) :
    total v ≤ n * b := by
  induction v with
  | nil => simp only [total, Nat.zero_mul, Nat.le_refl]
  | cons x xs ih =>
    simp only [allBelow] at h
    have hs := ih h.2
    simp only [total, Nat.succ_mul]
    omega
```

```
theorem total_le({n ∈ ℕ}, v: Families.Vec(ℕ, n), b ∈ ℕ, h: Families.allBelow(v, b)): Families.total(v) ≤ n * b

proof total_le: strategy induction(on = v)
```

## Limits

- A `match` whose result type depends on the index (`append(v, w):
  Vec(α, n + m)`) goes to Lean. So does a `match` at an index of its own
  that recurses, or on a family with several indices.
- Native `cases` takes a numeral index, or a field plus a numeral against
  one; a variable index is `induction`'s.
- Nested types (rose trees) have no native `match` or induction yet.
