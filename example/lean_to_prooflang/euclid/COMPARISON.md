# Euclid's theorem: Lean 4 → ProofLang

*For every n there is a prime p ≥ n.* This example takes a real Lean 4 proof
from Mathlib, imports it into ProofLang automatically, and compares it with a
ProofLang development of the same theorem written for readability. Every
claim below is checked by Lean's kernel or by a test.

## The three versions

| File | What it is | Checked by |
|---|---|---|
| Mathlib `v4.36.0`, `Mathlib/Data/Nat/Prime/Infinite.lean`, `Nat.exists_infinite_primes` | the original | Mathlib's CI |
| [`Imported.prooflang`](Imported.prooflang) | produced by `prooflang import-lean` from Lean's elaborated term | `prooflang verify`: kernel-verified |
| [`Baseline.lean`](Baseline.lean) | the same textbook argument in plain Lean 4, no Mathlib: the like-for-like baseline | compiles, and its axioms are audited by a test |
| [`Euclid.prooflang`](Euclid.prooflang) | that argument written in ProofLang | `prooflang verify`: 6/6 kernel-verified |
| [`EuclidAutomated.prooflang`](EuclidAutomated.prooflang) | the same theorems proved with ProofLang's automation (claims, strategies, `search`) and the standard library's `n!` | `prooflang verify`: 5/5 kernel-verified |

### What Mathlib has

```lean
theorem exists_infinite_primes (n : ℕ) : ∃ p, n ≤ p ∧ Prime p :=
  let p := minFac (n ! + 1)
  have f1 : n ! + 1 ≠ 1 := ne_of_gt <| succ_lt_succ <| factorial_pos _
  have pp : Prime p := minFac_prime f1
  have np : n ≤ p :=
    le_of_not_ge fun h =>
      have h₁ : p ∣ n ! := dvd_factorial (minFac_pos _) h
      have h₂ : p ∣ 1 := (Nat.dvd_add_iff_right h₁).2 (minFac_dvd _)
      pp.not_dvd_one h₂
  ⟨p, np, pp⟩
```

The proof is 10 lines because the work lives elsewhere. Line numbers below are
from `Mathlib/Data/Nat/Prime/Defs.lean` at `v4.36.0`:

- `Nat.Prime p` is **defined as `Irreducible p`** (lines 41–42), the
  abstract-algebra notion. The textbook meaning ("at least 2, divisible only by
  1 and itself") is a separate theorem, `Nat.prime_def`, with an 8-line proof
  (lines 97–104).
- The prime factor comes from **an algorithm**, `minFac`. It is a trial-division
  search, `minFacAux`, with well-founded recursion and a termination proof
  (lines 206–219). Its facts (`minFac_prime`, `minFac_dvd`, `minFac_pos`) are
  what the proof calls.
- The proof is a **term**: `<|` and `fun h =>` chains that describe how Lean
  builds the proof object, rather than the argument.

## 1. Importing it: `prooflang import-lean`

```sh
prooflang import-lean Mathlib.Data.Nat.Prime.Infinite \
    --decl Nat.exists_infinite_primes -o Imported.prooflang
```

1. **Lean exports the term.** `ProofLangExport.lean` loads the compiled module
   and writes the theorem's elaborated `Expr` as JSON:
   `∀ n : Nat, Exists (fun p => And (@LE.le Nat instLENat n p) (Nat.Prime p))`,
   plus the type and defining module of every constant it uses.
2. **It is converted to ProofLang IR.** The constants Lean elaborates notation
   into (`LE.le`, `And`, `Exists`, instance arguments) become ProofLang
   operators. `Nat.Prime` becomes the standard library's `Prime` (since 0.4.0).
   Before that, it was an [`extern`](../../../doc/language_spec.md), which is
   still what any constant outside the standard library becomes.
3. **It is printed as ProofLang**, with meaning-preserving rewrites:
   `n ≤ p ∧ …` under `∃ p` becomes the binder `∃ p ≥ n`.
4. **It is checked twice.**
   - The printed file is elaborated again, and every declaration's semantic hash
     must equal the hash computed from Lean's `Expr`. That proves the file
     means what the Lean declaration states, or nothing is written.
   - The proof *cites the original*, `exact @_root_.Nat.exists_infinite_primes n`, so
     Lean itself confirms the ProofLang statement is Mathlib's theorem when it
     kernel-verifies it.

The result:

```
import lean Mathlib.Data.Nat.Prime.Infinite

theorem exists_infinite_primes(n ∈ ℕ): ∃ p ≥ n: Prime(p)
```

`∃ p ≥ n: Prime(p)` reads closer to the mathematics than Lean's
`∃ p, n ≤ p ∧ Prime p`, and the semantic hash confirms it is the same statement.

## 2. Re-expressing it: `Euclid.prooflang`

The ProofLang version starts from the **textbook definition** instead of
`Irreducible`:

```
definition Prime(p ∈ ℕ) → Prop:
    p ≥ 2 ∧ ∀ d ∈ ℕ: d ∣ p → d = 1 ∨ d = p

theorem euclid: ∀ n ∈ ℕ: ∃ p ≥ n: Prime(p)
```

The intermediate results use `given:`/`prove:`:

```
theorem exists_prime_factor:
    given:
        m ∈ ℕ
        m ≥ 2
    prove:
        ∃ p ∈ ℕ: Prime(p) ∧ p ∣ m
```

It then **connects to Mathlib inside ProofLang**. `extern` names Mathlib's
`Nat.Prime`, and a verified theorem shows the two definitions agree:

```
theorem prime_iff(p ∈ ℕ): Prime(p) ↔ NatPrime(p)        -- 2-line proof
theorem euclid_mathlib(n ∈ ℕ): ∃ p ≥ n: NatPrime(p)
```

**`euclid_mathlib` and the imported `exists_infinite_primes` have the same
semantic hash**, `pl1:1f55b3e1…2231`. ProofLang identifies them as the same
statement, across different names, modules and proofs, and across spellings:
the extern `NatPrime` names the same Lean constant, with the same type, as
the standard library's `Prime`, so it has the same identity. Lean
independently kernel-verifies both, one by citing Mathlib and the other
self-contained.

(Before 0.4.0 the import produced an extern too, and the hash was
`pl1:cc609a9a…dc0f`. The standard library's `Prime` changed the identity of
`Nat.Prime`, not the meaning of the statement.)

## 3. Measured: is it shorter?

The ProofLang version is compared with the like-for-like `Baseline.lean`,
which uses the same argument with the same lemmas. The Mathlib bridge
(`NatPrime`, `prime_iff`, `euclid_mathlib`) is excluded, since the baseline has
no counterpart. The same rules apply to both languages. Code lines exclude
blanks and comments. Tokens are identifiers, numbers and single symbols.
`test/example/euclid_comparison_test.dart` measures these numbers and pins
this table:

<!-- metrics:begin -->
| | Lean 4 (`Baseline.lean`) | ProofLang (`Euclid.prooflang`) | ProofLang, automated (`EuclidAutomated.prooflang`) |
|---|---|---|---|
| Definitions | 5 lines, 54 tokens | 6 lines, 60 tokens | 2 lines, 30 tokens |
| Theorem statements | 6 lines, 92 tokens | 15 lines, 81 tokens | 8 lines, 71 tokens |
| Proofs | 37 lines, 323 tokens | 46 lines, 345 tokens | 21 lines, 171 tokens |
| Other (namespaces, module) | 2 lines, 4 tokens | 1 lines, 2 tokens | 1 lines, 2 tokens |
| **Total** | **50 lines, 473 tokens** | **68 lines, 488 tokens** | **32 lines, 274 tokens** |
| Proof steps: strategy / `by:` | — | 0 / 4 | 8 / 4 |
<!-- metrics:end -->

**Hand-written, ProofLang is not shorter.** `Euclid.prooflang` has about
the same tokens as the baseline, and more lines:

- **Statements use fewer tokens but more lines.** `given:`/`prove:` spends a
  line per assumption. The same theorems written with parameters,
  `theorem dvd_factorial(d, n ∈ ℕ, h₁: d > 0, h₂: d ≤ n): d ∣ factorial(n)`,
  would be one line each. The block form was chosen for readability.
- **Proofs are longer.** Each one sits in its own `proof name:` / `by:`
  declaration, which costs 2 lines per proof, and the tactics inside are the
  same Lean tactics.

**With automation, it is about a third shorter than the baseline** (32
lines and 274 tokens, against 50 and 473). `EuclidAutomated.prooflang`
proves the same theorems: the test checks that `prime_iff`,
`exists_prime_factor` and `euclid_mathlib` have the same semantic hashes
in both files. The savings come from three sources, and they should be
kept apart:

- **The standard library** (about a third of the saving). `n!` is
  Mathlib's factorial, so `factorial`, `factorial_pos` and `dvd_factorial`
  disappear. Their facts are Mathlib's (`positivity` knows `n! > 0`). That
  is reuse, not automation.
- **Claims plus strategies.** `euclid` is now 4 claims and a closing
  `strategy automatic`, with no witness written by hand. Two claims are
  found by `strategy search`. `exists_prime_factor` is applied through the
  **shape index**: its conclusion `∃ p: Prime(p) ∧ p ∣ ?m` matches the
  claim. `prime_factor_large` (conclusion `p ≥ n`) is offered because the
  claim supplies both of its hypotheses.
- **A Mathlib citation in place of strong induction.**
  `exists_prime_factor` cites `Nat.exists_prime_and_dvd` in one line and
  converts with `prime_iff` by `strategy simplify`.

Four `by:` lines remain. Three are citations of an implication
(`Nat.dvd_factorial`, `Nat.dvd_add_right`, `Nat.exists_prime_and_dvd`),
which ProofLang's strategies do not apply as Mathlib lemmas: the indexes
hold ProofLang theorems only. The fourth is the bridge's `simpa`.

## 4. What ProofLang does improve here

- **The definition.** `Prime` is stated the way the mathematics states it, where
  Mathlib uses `Irreducible` plus an 8-line theorem to recover that reading. Its
  equivalence with Mathlib's definition is a verified ProofLang theorem with a
  2-line proof.
- **Statements.** The imported Mathlib statement and the hand-written one both
  read `∃ p ≥ n: …`. Lean's elaborated `∃ p, n ≤ p ∧ …` with
  `@LE.le ℕ instLENat` stays in the generated code.
- **Identity.** Two independently written statements are recognised as the same
  theorem by their semantic hash, so nobody has to compare them by eye. This
  is the mitigation for the risk of stating the wrong theorem (`doc/risks.md`
  R1).
- **Faithful import.** The importer never approximates. What it writes is
  checked against Lean's term, and proven by citing the original.

## 5. Gaps this example exposed

| Gap | Status |
|---|---|
| ProofLang statements could not name Mathlib constants | **fixed:** `extern` declarations, type-checked by Lean |
| No `∃ p ≥ n` / `∀ ε > 0` binders | **fixed:** relation binders, same meaning as Lean's binder predicates |
| A file could not say which Lean module its proofs need | **fixed:** `import lean <Module>` |
| No Lean → ProofLang importer | **fixed:** `prooflang import-lean` for theorems, definitions, universe-polymorphic declarations and classes (`extern class`) |
| An error in a non-theorem declaration did not fail verification | **fixed:** an error anywhere outside an audited theorem now fails the whole module |
| `strategy automatic` cannot do induction or construct witnesses | **fixed (0.4/0.5):** `strategy induction`, `search`, claims, and the shape index (`EuclidAutomated.prooflang`) |
| Strategies cannot apply Mathlib implications (`Nat.dvd_factorial`) | **open:** the lemma and shape indexes hold ProofLang theorems only |
