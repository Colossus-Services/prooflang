# ProofLang

**Express mathematics. Verify everything.**

ProofLang is a higher-level formal mathematics language. Its compiler is
written in Dart and compiles to **Lean 4 + Mathlib**. Lean's kernel is the only
trusted verifier: nothing is called *verified* until Lean has accepted it.

```
theorem positive_product:
    given:
        a, b ∈ ℝ
        a > 0
        b > 0
    prove:
        a * b > 0

proof positive_product:
    strategy automatic
```

## Status

Version 0.1.0 is the first release, covering Phases 0–3. See
[`doc/roadmap.md`](doc/roadmap.md).

- **Phase 0:** the specification.
- **Phase 1:** the front end.
- **Phase 2:** semantic analysis, elaborating into a typed IR.
- **Phase 3:** Lean 4 code generation and **kernel verification**.

All 20 benchmark examples (23 proof obligations) are verified by Lean 4.36.0
with Mathlib `v4.36.0`.

## Requirements for verification

You need Lean via [elan](https://lean-lang.org/install), and a built Mathlib
at `v4.36.0`, meaning a Lake workspace that requires it and has run
`lake exe cache get`. One copy (~8 GB) serves every project.

ProofLang uses the first Mathlib it finds:

1. `--lean-packages <workspace>/.lake/packages`
2. `$PROOFLANG_LEAN_PACKAGES`
3. `prooflang.toml`: `[lean] packages = "…"`
4. A cache folder named `prooflang/mathlib-v4.36.0`, checked automatically:

   | Platform | Folders checked, in order |
   |---|---|
   | macOS | `~/Library/Caches`, then `$XDG_CACHE_HOME`, then `~/.cache` |
   | Linux | `$XDG_CACHE_HOME`, then `~/.cache` |
   | Windows | `%LOCALAPPDATA%` |

A cache folder holding a different Mathlib version is skipped with a note.
If nothing is found, `build` reports every folder it checked. Everything
except `build` and `verify` works without Lean.

To set up the shared Mathlib on a fresh machine (in the cache folder above;
it downloads the prebuilt files, so nothing is compiled):

```sh
tool/setup_mathlib.sh
```

## Usage

```sh
dart pub get

# Build and kernel-verify (needs Lean + Mathlib, see above)
dart run bin/prooflang.dart verify example/benchmark
#   ✓ verified  Benchmark.PositiveProduct.positive_product
#   …
#   20 modules, 23 obligations: 23 verified, 0 failed, 0 open

# Look at the Lean that is generated, or explain one declaration
dart run bin/prooflang.dart compile example/benchmark/05_positive_product.prooflang --target lean
dart run bin/prooflang.dart explain positive_product example/benchmark

# Import a Lean/Mathlib theorem as ProofLang (statement converted and
# self-checked; the proof cites the original)
dart run bin/prooflang.dart import-lean Mathlib.Data.Nat.Prime.Infinite \
    --decl Nat.exists_infinite_primes

# Check sources through the front-end phases only (parse, semantic, type)
dart run bin/prooflang.dart check example/benchmark
dart run bin/prooflang.dart check example/prooflang_project --format json
dart run bin/prooflang.dart check Main.prooflang --info   # also open obligations

# Look inside: tokens, AST, typed IR, dependencies, proof obligations
dart run bin/prooflang.dart inspect example/benchmark/05_positive_product.prooflang --format ast
dart run bin/prooflang.dart inspect example/benchmark/05_positive_product.prooflang --format ir
dart run bin/prooflang.dart inspect example/benchmark/19_monoid.prooflang --format obligations
```

`--format obligations` prints every goal as a readable sequent, for example
`a: ℝ, b: ℝ, h₁: a > 0, h₂: b > 0 ⊢ a * b > 0`, together with its IR. An
external tool or AI agent can work on a goal without reading Lean.

## Example: from Mathlib to ProofLang

[`example/lean_to_prooflang/euclid/`](example/lean_to_prooflang/euclid/COMPARISON.md)
takes Euclid's theorem from Mathlib and works through it in four steps:

1. Imports it automatically with `import-lean`.
2. Writes the same argument in ProofLang with the textbook definition of prime.
3. Proves that definition equivalent to Mathlib's.
4. Shows the two statements have the same semantic hash.

All of it is kernel-verified. The measured comparison with a plain Lean 4
version is reported honestly: ProofLang's statements and definitions read
closer to the mathematics, but this example is *not* shorter. Its proofs need
induction, which proof automation does not do yet (Phase 5).

## The language at a glance

- **Declarations:** `definition`, `theorem` (written inline or as
  `given:`/`prove:`), `proof` (`strategy automatic`, `strategy search(…)`, or a
  verbatim Lean `by:` block), `structure` with `laws:`, `instance`, `law` and
  `axiom`.
- **Notation:** `∀ ∃ ∃! λ ∧ ∨ ¬ → ↔ = ≠ < ≤ ∈ ∉ ⊆ ∪ ∩ × ∘ ∣`. Each has an ASCII
  alias (`forall`, `->`, `in`, `<=`, `union`, …).
- **Notation forms:** set builder `{x ∈ S | P}`, absolute value `|x|`, and
  dependent types `(x: A) → B(x)`.
- **Structure:** indentation is significant. Laws of a structure are proof
  obligations that each instance must discharge.

The full grammar is in [`doc/language_spec.md`](doc/language_spec.md).

## Documentation

| Document | Contents |
|---|---|
| [architecture](doc/architecture.md) | pipeline, layers, phases, determinism, trust boundary |
| [language_spec](doc/language_spec.md) | lexical rules, grammar, precedence |
| [semantic_model](doc/semantic_model.md) | meaning, identity, semantic hashing |
| [type_system](doc/type_system.md) | dependent types, with Lean as the authority |
| [ir_spec](doc/ir_spec.md) | typed IR, proof graph, serialization |
| [lean_backend](doc/lean_backend.md) | code generation, Lake, source maps, verification records, importer |
| [proof_engine](doc/proof_engine.md) | strategies, resource limits, AI interface |
| [roadmap](doc/roadmap.md) | phases and task breakdown |
| [testing](doc/testing.md) · [risks](doc/risks.md) | acceptance criteria, risks |

## Development

```sh
dart analyze
dart test -x lean     # Lean-backed tests (Phase 3+) are tagged `lean`
UPDATE_GOLDENS=1 dart test test/golden   # regenerate golden files, then review the diff
```
