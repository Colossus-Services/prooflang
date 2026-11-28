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

The certificate's producer is **not trusted**. A certificate and manifest
written by hand get nothing verified that Lean would not verify. What
offline verification does trust, explicitly:
- **ProofLang's kernel:** about 3,900 lines of Dart in a layer that imports
  nothing else.
- **The statement converter,** for `link: hash` records.
- **Two pin files.** Both are generated reproducibly from the pinned Lean
  and Mathlib, and committed for review:
  - the kernel pins (`lib/src/kernel/kernel_pins_data.dart`);
  - the library pins (`lib/src/kernel/pins/mathlib-v4.36.0.pins.gz`).

An obligation is verified offline iff:

1. **The certificate is for this source.** The manifest records the
   SHA-256 of each generated Lean module.
   - `verify --offline` regenerates the Lean from the sources (no Lean
     needed), with the search scripts the certified build replayed (shipped
     in the certificate), and requires the same text and obligation id.
   - The header comment is not hashed. It holds a working-directory path,
     so ignoring it lets a certificate be verified from anywhere.
2. **The kernel accepts the whole certificate,** down to `Init`. That
   covers Mathlib's definitions, inductive types and recursors, not only
   the project's theorems. A declaration the certificate does not contain
   cannot be referred to.
3. **The kernel's own extensions are Lean's.** The kernel treats some
   declarations specially: `Nat` and its literal arithmetic (`Nat.add`,
   `Nat.ble`, …), `Bool`, `String`, `Eq`, the quotients, and the axioms
   `propext`, `Classical.choice` and `Quot.sound`. These, and everything
   their meaning depends on (254 declarations), are **kernel-pinned**: a
   certificate declaring any of those names with different content is
   rejected.
   - Without this, a certificate could define `Nat.add a b := a` and still
     get `2 + 3 = 5` by computation, which proves `False`.
   - It could also declare `propext : False` and pass the axiom audit.
4. **The axioms are allowed.** The theorem depends only on the
   kernel-pinned standard axioms, plus the project's declared `axiom`s.
   Each of those must state exactly the ProofLang axiom (converted back,
   same semantic hash). `sorryAx` fails it.
5. **The statement means the ProofLang theorem** (`link: hash`):
   - Converted back to ProofLang by the importer (`LeanToIr`, as
     `import-lean` does), it has the theorem's semantic hash.
   - Every declaration its meaning depends on is genuine. The meaning
     closure is every non-theorem reachable through types, definition
     bodies, constructors and recursors; a proof can never change a
     meaning, so theorems are left out.
     - A **library** declaration must match its **library pin**. A
       mismatch means the certificate redefined Mathlib (for example
       `Nat.Prime := True`), and fails the theorem outright.
     - A **project** definition or axiom must convert back to the
       ProofLang declaration's hash.
6. **Otherwise the obligation fails.** When something cannot be linked,
   the record says what and why, with `link: source`: a recursive
   definition, an inductive type or structure, an instance law, or a
   library declaration outside the pins. It would hold if Lean elaborated
   the generated source. `--trust-elaboration` accepts it as such, and the
   record keeps `link: source`. A statement that converts to a
   *different* meaning always fails.

Measured:

| Project | Offline, strict | With `--trust-elaboration` | What is not linked |
|---|---|---|---|
| Euler example | 18/18 | 18/18 | nothing |
| Euclid example | 10/12 | 12/12 | the recursive `factorial` |
| 20-module benchmark | 18/23 | 23/23 | a recursive definition, a structure, 3 instance laws |

Linking recursive definitions (through their equation lemmas), inductive
types and instances is the next step for strict coverage.

## Library pins

`lib/src/kernel/pins/mathlib-v4.36.0.pins.gz` holds the content digest
(`kernel_digest.dart`) of every non-theorem declaration in the environment
of the standard library's Lean modules: 141,127 declarations, 3.5 MB. A
digest is content-based: binder names are ignored, while binder infos,
universe parameters, values and every inductive datum are included.
Regenerate it on a toolchain bump, with Lean and the pinned Mathlib:

```
dart run tool/prelude_roots.dart --imports > /tmp/std_imports.txt
cd <mathlib workspace>
lake env lean --run <prooflang>/lib/src/kernel/ProofLangCertify.lean --pins \
    /tmp/library.plcert $(cat /tmp/std_imports.txt) --
dart run tool/pin_library.dart /tmp/library.plcert \
    lib/src/kernel/pins/mathlib-v4.36.0.pins.gz
```

The kernel pins come from `tool/pin_kernel.dart`, run on a certificate of
the foundation roots listed in that tool.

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
- **Strict input.** Every number in a certificate is unsigned decimal, so
  a negative literal or projection index is rejected. Recursive and
  reflexive flags are computed, never taken from the certificate.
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
