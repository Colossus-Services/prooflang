# Independent verification

Since 0.6.0, ProofLang can verify proofs **without Lean**. A build that has
Lean (`prooflang build --certify`) exports a *certificate*: every verified
theorem's proof term, with everything it depends on down to Lean's `Init`.
`prooflang verify --offline` then re-checks it with **ProofLang's own
kernel**, written in Dart (`lib/src/kernel/`). No Lean, Lake or Mathlib is
needed on that machine. CI runs it on a runner with no Lean installed.

```
prooflang build --certify      # with Lean: verify, and write generated/certificate/
prooflang verify --offline     # anywhere: ProofLang's kernel, no Lean
prooflang check-certificate generated/certificate/certificate.plcert
```

Producing *new* proofs still needs Lean. Proof search, tactics and the
elaboration of the generated source all run there. Stage 2 of the plan,
below, moves those into ProofLang.

## What is checked, and what is trusted

An obligation is verified offline iff:

1. **The certificate is for this source.** The manifest records the
   SHA-256 of each generated Lean module. `verify --offline` regenerates
   the Lean from the sources (no Lean needed) and requires the same text,
   and the same obligation id.
2. **The kernel accepts the whole certificate.** That includes every
   declaration down to `Init`: Mathlib's definitions, inductive types and
   recursors, not only the project's theorems. Nothing in a certificate is
   trusted. A declaration the certificate does not contain cannot be
   referred to.
3. **The axioms are allowed.** The theorem depends only on `propext`,
   `Classical.choice` and `Quot.sound`, plus the project's declared
   `axiom`s. `sorryAx` fails it.
4. **The statement is the ProofLang theorem.** The certified theorem's type
   is converted back to ProofLang IR by the importer (`LeanToIr`, as
   `import-lean` does). Its semantic hash must equal the theorem's.
   - **`link: hash`** means checked, with nothing trusted.
   - **`link: source`** is used when the statement cannot be converted back
     (instance laws, today). It is then accepted as Lean's elaboration of
     the hash-matched generated source, and the record says so.
   - A statement that converts to a **different** meaning always fails.

The trusted base of offline verification is ProofLang's kernel, about
3,300 lines of Dart with comments, in a layer that imports nothing else.
Add the statement converter for `link: hash` records. The certificate's
producer is not trusted.

## The certificate (`PLCERT 1`)

`lib/src/kernel/ProofLangCertify.lean` writes it, and its header documents
the format. In short:
- **Hash-consed.** Names, universe levels and expressions are numbered and
  written once.
- **One record per line,** each after everything it refers to.
- **Grouped.** An inductive block is written as its types, then its
  constructors, then its recursors.
- **Quotients together.** The four quotient constants are always written
  together, as Lean's kernel adds them.

Measured sizes, with Lean 4.36 and Mathlib v4.36:

| Project | Declarations | Size | Kernel check |
|---|---|---|---|
| Euclid example | 3,331 | 5 MB | 0.8 s |
| Euler example | 9,263 | 15 MB | 2 s |
| 20-module benchmark | 11,010 | 19 MB | 29 s |

## The kernel

`lib/src/kernel/` follows the design of Lean 4's kernel.

- **Terms.** Lean's core calculus: sorts with universe levels, constants,
  application, λ, Π, `let`, literals and projections. Terms are locally
  nameless, and equality is α-equivalence.
- **Levels.** Equivalence and `≥` are decided by case analysis on the
  parameters that decide an `imax`, with each case normalised exactly.
- **Reduction.**
  - β, ζ and δ reduction, with lazy δ by definitional height.
  - ι reduction, with the K rule and structure η.
  - Quotient reduction.
  - Lean's literal arithmetic on `Nat` (`Nat.add`, `Nat.mul`, `Nat.ble`, …,
    computed on big integers).
- **Definitional equality.** Proof irrelevance, η, structure η and
  unit-like types.
- **Declarations.**
  - Axioms, definitions, theorems and opaques: the type is a type, and the
    value has it.
  - Quotients: exactly Lean's built-in signatures.
  - Inductive blocks: shared parameters, strict positivity, universe
    constraints and constructor results. Recursors are *generated* by the
    kernel, and a certificate's recursor is accepted only if identical.
  - Nested inductives (`Lean.Syntax`, through `Array`) are eliminated into
    auxiliary types and translated back, as Lean does.
- **Fuel.** Every reduction step costs fuel, and exhausting it is a
  rejection. So is a stack overflow on a pathological term.
- **Conservative where unsupported.** String-literal expansion is not
  supported, so it can only cause a rejection, never an acceptance.

**Testing.**
- **Acceptance.** The kernel must accept what Lean accepted: the
  benchmark, both examples, and an `Init` fixture with a nested inductive.
- **Rejection.** It must reject every mutation tried:
  - a theorem given another theorem's proof, or a different statement;
  - swapped recursor rules;
  - a missing declaration;
  - an unsafe declaration;
  - a non-positive constructor;
  - a field in too large a universe;
  - large elimination from a two-constructor `Prop`;
  - `2 + 2 = 5` by `rfl`;
  - a tampered project certificate.

## Plan

- **Stage 1 (0.6.0, done):** verification without Lean. Certificates, the
  kernel, `verify --offline`, statement linking, and the no-Lean CI job.
- **Stage 2:** building without Lean, which means producing proof terms in
  ProofLang:
  - elaborate statements to kernel terms in Dart: instances, numerals,
    casts, `match` and recursion compilation;
  - native strategies that produce terms: citations, `rfl`, `decide`,
    `induction`, rewriting, then linear arithmetic and search;
  - library snapshot certificates, so those terms can be checked against
    Mathlib without Lean.

  `by:` blocks are Lean tactic text, so they always need Lean (or a
  certificate).
