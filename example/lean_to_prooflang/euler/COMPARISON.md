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
| [`Euler.prooflang`](Euler.prooflang) | the same proof in ProofLang, with textbook definitions | `prooflang verify`: 7/7 kernel-verified |
| [`Bridge.prooflang`](Bridge.prooflang) | the ProofLang statement, proved by Mathlib's theorem | `prooflang verify`: kernel-verified |

`prooflang verify example/lean_to_prooflang/euler` verifies all three modules:
9 of 9 obligations.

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

theorem pow_totient(x ∈ ℕ, n ∈ ℕ, h: Coprime(x, n)): ModEq(n, x ^ totient(n), 1)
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
theorem prod_mul_mod(a ∈ ℕ, n ∈ ℕ, ha: Coprime(a, n)):
    (∏ r ∈ Residues(n): a * r % n) = ∏ r ∈ Residues(n): r
theorem prod_coprime(n ∈ ℕ): Coprime(∏ r ∈ Residues(n): r, n)
theorem euler(a ∈ ℕ, n ∈ ℕ, ha: Coprime(a, n)): ModEq(n, a ^ Totient(n), 1)
theorem fermat(a ∈ ℕ, p ∈ ℕ, hp: Prime(p), ha: ¬ (p ∣ a)): ModEq(p, a ^ (p - 1), 1)
```

These say the following:

1. Multiplying by a maps residues to residues.
2. It does so injectively.
3. So it permutes them, and the products agree.
4. The product is coprime to n.
5. So it cancels, leaving a^φ(n) ≡ 1.
6. Fermat follows, because φ(p) = p − 1.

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
| | Lean 4 (`Baseline.lean`) | ProofLang (`Euler.prooflang`) |
|---|---|---|
| Definitions | 2 lines, 25 tokens | 9 lines, 107 tokens |
| Theorem statements | 14 lines, 260 tokens | 10 lines, 251 tokens |
| Proofs | 35 lines, 344 tokens | 45 lines, 393 tokens |
| Other (namespaces, module) | 7 lines, 14 tokens | 5 lines, 14 tokens |
| **Total** | **58 lines, 643 tokens** | **69 lines, 765 tokens** |
<!-- metrics:end -->

**Again, ProofLang is not shorter overall.**

- **Definitions are longer because ProofLang states them.** The baseline uses
  Mathlib's `Nat.ModEq`, `Nat.Coprime` and `Nat.totient` and defines only
  `residues`. ProofLang defines all four and declares `Prime` as an `extern`.
  That is the point of the textbook version, and it accounts for 82 of the
  122-token difference.
- **Statements are shorter.** They take 10 lines against 14 and slightly fewer
  tokens. `∀ r, s ∈ Residues(n): …` and `r ∈ Residues(n)` as a parameter
  replace Lean's `Set.InjOn` and the `(hr : r ∈ …)` binders.
- **Proofs are longer**, for two reasons:
  - The same `proof name:` / `by:` overhead as Euclid.
  - ProofLang has no `Finset.image` yet. The permutation step `image_mul_mod`
    is a separate theorem in the baseline but is inlined as a `have` in
    `prod_mul_mod`.

  The tactics are Lean tactics either way. Automation (Phase 5) is still the
  lever for shorter proofs.

## 4. What ProofLang does improve here

- **The definitions are the mathematics.** φ(n) is
  `card({r ∈ range(n) | gcd(n, r) = 1})`, and congruence is `a % n = b % n`.
  The bridge shows, with a kernel check, that these are exactly Mathlib's.
- **The argument is visible in the statements.** The six statements above are
  the textbook proof outline. Mathlib's statement hides a detour through `ZMod`
  and group theory.
- **The proof is self-contained.** It needs only finite products and gcd, so a
  reader does not need Lagrange's theorem to follow it.

## 5. Gaps this example exposed

| Gap | Status |
|---|---|
| No finite sets, so φ(n) could not be defined | **fixed:** `Finset(α)`, `range(n)`, `card(S)`, `{x ∈ S \| P}` over a Finset, and `∏ x ∈ S: f(x)` / `∑ x ∈ S: f(x)` (ASCII `prod` / `sum`), mapped to Mathlib's `Finset` |
| No `gcd` in the prelude | **fixed:** `gcd(a, b)` maps to `Nat.gcd` |
| No `Finset.image`, so the permutation step is inlined | **open** |
| Statements that are equal only by unfolding definitions get different hashes | **by design:** hashes do not unfold, and a bridge theorem checks the equality in the kernel |
| `strategy automatic` cannot do these proofs | **open (Phase 5)** |
