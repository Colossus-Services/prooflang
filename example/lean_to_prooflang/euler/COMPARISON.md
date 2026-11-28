# Euler's theorem: Lean 4 → ProofLang

*If a is coprime to n, then a^φ(n) ≡ 1 (mod n).* This is the second
Lean → ProofLang example, after [Euclid](../euclid/COMPARISON.md), and a harder
one. Mathlib's proof goes through group theory. This example imports it, then
proves the theorem again from scratch with the classic counting argument, both
in plain Lean and in ProofLang, and derives Fermat's little theorem from it.
Every claim below is checked by Lean's kernel or by a test.

## The versions

| File | What it is | Checked by |
|---|---|---|
| Mathlib `v4.36.0`, `Mathlib/FieldTheory/Finite/Basic.lean`, `Nat.ModEq.pow_totient` | the original | Mathlib's CI |
| [`Imported.prooflang`](Imported.prooflang) | produced by `prooflang import-lean` | `prooflang verify`: kernel-verified |
| [`Baseline.lean`](Baseline.lean) | the elementary proof in plain Lean 4: the like-for-like baseline | compiles against Mathlib's elementary library |
| [`Euler.prooflang`](Euler.prooflang) | the same proof in ProofLang, with textbook definitions | `prooflang verify`: 8/8 kernel-verified |
| [`Bridge.prooflang`](Bridge.prooflang) | the ProofLang statement, proved by Mathlib's theorem | `prooflang verify`: kernel-verified |
| [`EulerAutomated.prooflang`](EulerAutomated.prooflang) | the same theorems, with automation where it applies | `prooflang verify`: 8/8 kernel-verified |

`prooflang verify example/lean_to_prooflang/euler` verifies all four modules:
18 of 18 obligations.

### What Mathlib has

```lean
theorem Nat.ModEq.pow_totient {x n : ℕ} (h : Nat.Coprime x n) : x ^ φ n ≡ 1 [MOD n]
```

The proof is short, but it rests on a large amount of algebra:

- It moves into `ZMod n`, the integers mod n as a ring.
- There, x becomes a **unit**, an element of the group `(ZMod n)ˣ`.
- `ZMod.card_units_eq_totient` says that group has φ(n) elements.
- **Lagrange's theorem** (`pow_card_eq_one`) gives `u ^ card = 1` in any finite
  group.
- The result is then transported back to `ℕ`.

None of the textbook counting argument is visible in it.

## 1. Importing it

```sh
prooflang import-lean Mathlib.FieldTheory.Finite.Basic \
    --decl Nat.ModEq.pow_totient -o Imported.prooflang
```

```
import lean Mathlib.FieldTheory.Finite.Basic

theorem pow_totient(x ∈ ℕ, n ∈ ℕ, h: Coprime(x, n)): x ^ totient(n) ≡ 1 (mod n)
```

This is harder than Euclid for the importer in two ways:

- **Implicit parameters.** `{x n : ℕ}` become ordinary parameters.
- **Three Mathlib constants.** `Nat.Coprime`, `Nat.ModEq` and `Nat.totient`
  map to the standard library's `Coprime`, `ModEq` and `totient`. In 0.3.0,
  before the NumberTheory prelude existed, each became an `extern`, with the
  Lean module that defines it.

The same self-check as Euclid applies. The printed file is re-elaborated, and
its hash must equal the one computed from Lean's term. The proof cites the
original. This example caught a real importer bug in 0.4.0: a hypothesis
over a std predicate, `h: Coprime(x, n)`, was classified as data. The
self-check refused the import instead of writing a wrong file.

## 2. Re-proving it: `Euler.prooflang`

The definitions are the textbook ones. **Finite sets**, added to ProofLang for
this example, make φ(n) a plain count:

```
definition ModEq(n ∈ ℕ, a ∈ ℕ, b ∈ ℕ) → Prop:
    a % n = b % n

definition Coprime(a ∈ ℕ, b ∈ ℕ) → Prop:
    gcd(a, b) = 1

definition Residues(n ∈ ℕ) → Finset(ℕ):
    {r ∈ range(n) | gcd(n, r) = 1}

definition Totient(n ∈ ℕ) → ℕ:
    card(Residues(n))
```

The argument reads in its statements:

```
theorem mul_mod_mem(a ∈ ℕ, n ∈ ℕ, ha: Coprime(a, n), r ∈ Residues(n)):
    a * r % n ∈ Residues(n)
theorem mul_mod_injective(a ∈ ℕ, n ∈ ℕ, ha: Coprime(a, n)):
    ∀ r, s ∈ Residues(n): a * r % n = a * s % n → r = s
theorem image_mul_mod(a ∈ ℕ, n ∈ ℕ, ha: Coprime(a, n)):
    {a * r % n | r ∈ Residues(n)} = Residues(n)
theorem prod_mul_mod(a ∈ ℕ, n ∈ ℕ, ha: Coprime(a, n)):
    (∏ r ∈ Residues(n): a * r % n) = ∏ r ∈ Residues(n): r
theorem prod_coprime(n ∈ ℕ): Coprime(∏ r ∈ Residues(n): r, n)
theorem euler(a ∈ ℕ, n ∈ ℕ, ha: Coprime(a, n)): ModEq(n, a ^ Totient(n), 1)
theorem fermat(a ∈ ℕ, p ∈ ℕ, hp: Prime(p), ha: ¬ (p ∣ a)): ModEq(p, a ^ (p - 1), 1)
```

These say the following:

1. Multiplying by a maps residues to residues.
2. It does so injectively.
3. So it permutes them: the image is all of them.
4. So the products agree.
5. The product is coprime to n.
6. So it cancels, leaving a^φ(n) ≡ 1.
7. Fermat follows, because φ(p) = p − 1.

**Elementary.** No proof in `Euler.prooflang` mentions `ZMod`, units, orders
or Lagrange. Its generated Lean does not import
`Mathlib.FieldTheory.Finite.Basic`, the module where Mathlib proves Euler, and
a test checks this.

### The bridge to Mathlib

[`Bridge.prooflang`](Bridge.prooflang) states `euler` again, with the textbook
definitions, and proves it in one line by Mathlib's group-theoretic theorem:

```
theorem euler_mathlib(a ∈ ℕ, n ∈ ℕ, ha: Coprime(a, n)): ModEq(n, a ^ Totient(n), 1)

proof euler_mathlib:
    by: exact Nat.ModEq.pow_totient ha
```

Lean accepts this only because `ModEq`, `Coprime` and `Totient` are, *by
definition*, Mathlib's `Nat.ModEq`, `Nat.Coprime` and `Nat.totient`. The
kernel therefore confirms that the textbook definitions are not an
approximation.

Unlike Euclid, the hashes do not match. `Euler.euler` mentions the example's
own textbook definitions, while the import mentions Mathlib's (the standard
library's `Coprime`, `ModEq` and `totient`). They are equal by unfolding, and
the semantic hash compares statements without unfolding definitions. The
bridge is the kernel's check of that equality.

## 3. Measured: is it shorter?

The comparison is against `Baseline.lean`, which uses the same argument and
the same Mathlib lemmas. `Bridge.prooflang` is not counted. The counting rules
are those of the Euclid example. `test/example/euler_comparison_test.dart`
measures the numbers and pins this table:

<!-- metrics:begin -->
| | Lean 4 (`Baseline.lean`) | ProofLang (`Euler.prooflang`) | ProofLang, automated (`EulerAutomated.prooflang`) |
|---|---|---|---|
| Definitions | 2 lines, 25 tokens | 8 lines, 94 tokens | 8 lines, 94 tokens |
| Theorem statements | 14 lines, 260 tokens | 12 lines, 291 tokens | 12 lines, 291 tokens |
| Proofs | 35 lines, 344 tokens | 44 lines, 348 tokens | 46 lines, 369 tokens |
| Other (namespaces, module) | 7 lines, 14 tokens | 5 lines, 14 tokens | 5 lines, 14 tokens |
| **Total** | **58 lines, 643 tokens** | **69 lines, 747 tokens** | **71 lines, 768 tokens** |
| Proof steps: strategy / `by:` | — | 0 / 8 | 3 / 9 |
<!-- metrics:end -->

**Again, ProofLang is not shorter overall.**

- **Definitions are longer because ProofLang states them.** The baseline uses
  Mathlib's `Nat.ModEq`, `Nat.Coprime` and `Nat.totient` and defines only
  `residues`. ProofLang defines all four. That is the point of the textbook
  version, and it accounts for 69 of the 104-token difference. (`Prime` is
  the standard library's since 0.4.0, so it is no longer declared.)
- **Statements take fewer lines but more tokens.** They are 12 lines against
  14, but 291 tokens against 260.
  - `∀ r, s ∈ Residues(n): …` and `r ∈ Residues(n)` as a parameter replace
    Lean's `Set.InjOn` and the `(hr : r ∈ …)` binders.
  - The names are longer. `Coprime(a, n)` and `Residues(n)` take more tokens
    than `a.Coprime n` and `residues n`.
- **Proofs are now about even**: 348 tokens against 344.
  - Since 0.4.0, the permutation step `image_mul_mod` is a separate theorem,
    stated with the set image `{a * r % n | r ∈ Residues(n)}`, as in the
    baseline. Before, it had to be inlined.
  - What remains is the `proof name:` / `by:` overhead, which costs lines
    rather than tokens. The tactics are Lean tactics either way.

**Automation does not shorten this proof.** `EulerAutomated.prooflang`
proves the same eight theorems: the test checks that every statement has the
same semantic hash as in `Euler.prooflang`. It is 2 lines *longer*. That is
a measured negative result, and it shows where ProofLang's automation stops:

- **The Finset plumbing stays cited.** `mul_mod_mem`, `mul_mod_injective`,
  `image_mul_mod`, `prod_mul_mod` and `prod_coprime` need specific Mathlib
  lemmas (`Finset.card_image_of_injOn`, `Finset.prod_image`,
  `Nat.ModEq.cancel_left_of_coprime`, …). No portfolio tactic finds them,
  and the strategies' lemma indexes hold ProofLang theorems only.
- **Search does the corollary.** In `fermat`, the claims `Totient(p) = p - 1`
  and `ModEq(p, a ^ Totient(p), 1)` are each found by `strategy search`.
  The shape index offers `totient_prime` and `euler`, whose conclusions
  match and whose hypotheses are in context. `strategy automatic` then
  rewrites one claim with the other. That costs 6 lines where the citation
  `rw [← totient_prime p hp]; exact euler …` costs 2. The automated
  version's value is that no lemma name or argument is written by hand, not
  brevity.

The lever this example points to is a Mathlib-backed lemma index, which
would offer `Finset.prod_image`-like lemmas to `search` by shape. That is
open (§5).

## 4. What ProofLang does improve here

- **The definitions are the mathematics.** φ(n) is
  `card({r ∈ range(n) | gcd(n, r) = 1})`, and congruence is `a % n = b % n`.
  The bridge shows, with a kernel check, that these are exactly Mathlib's.
- **The argument is visible in the statements.** The seven statements above are
  the textbook proof outline. Mathlib's statement hides a detour through `ZMod`
  and group theory.
- **The proof is self-contained.** It needs only finite products and gcd, so a
  reader does not need Lagrange's theorem to follow it.

## 5. Gaps this example exposed

| Gap | Status |
|---|---|
| No finite sets, so φ(n) could not be defined | **fixed:** `Finset(α)`, `range(n)`, `card(S)`, `{x ∈ S \| P}` over a Finset, and `∏ x ∈ S: f(x)` / `∑ x ∈ S: f(x)` (ASCII `prod` / `sum`), mapped to Mathlib's `Finset` |
| No `gcd` in the prelude | **fixed:** `gcd(a, b)` maps to `Nat.gcd` |
| No `Finset.image`, so the permutation step is inlined | **fixed (0.4.0):** set image `{f(x) \| x ∈ S}`, mapped to `Finset.image` / `Set.image` |
| No `Prime` in the prelude, so it was an extern | **fixed (0.4.0):** the NumberTheory prelude |
| Statements that are equal only by unfolding definitions get different hashes | **by design:** hashes do not unfold, and a bridge theorem checks the equality in the kernel |
| `strategy automatic` cannot do these proofs | **partly addressed (0.4.0, 0.5.0):** claims, `calc`, the `induction` / `simplify` / `rewrite` / `search` strategies and the shape index. `EulerAutomated.prooflang` measures what they do here: the corollary, not the Finset steps |
| Strategies cannot find Mathlib lemmas by shape | **open:** the indexes hold ProofLang theorems only |
