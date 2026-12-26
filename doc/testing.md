# Testing strategy and acceptance criteria

Deliverable 10.

## 1. Test kinds

| Kind | Where | What it pins |
|---|---|---|
| Unit | `test/<layer>/` | individual functions and classes (lexer rules, span math, precedence) |
| Golden (parse) | `test/golden/valid/*.prooflang` + `*.ast.txt` | the exact AST shape of representative sources |
| Golden (diagnostics) | `test/golden/invalid/*.prooflang` + `*.diagnostics.txt` | the code, position, message and recovery of every error class |
| Round-trip | `test/ast/roundtrip_test.dart` | `parse(print(parse(x))) == parse(x)` (structural, spans ignored) over all goldens and the benchmark |
| Meta | `test/meta/` | the version pin, layering rules |
| CLI | `test/cli/` | exit codes, phase labelling, text and JSON output |
| Semantic equivalence *(Phase 2)* | `test/semantics/equivalence/*.prooflang` | groups of sources that **must** share a semantic hash, and pairs that must **not** |
| Codegen golden *(Phase 3)* | `test/golden/lean/` | byte-exact generated Lean and source maps |
| Verification *(Phase 3, tag `lean`)* | `test/lean/` | the benchmark builds with Lake, every theorem is verified, and the axiom audit passes |
| Negative verification *(Phase 3, tag `lean`)* | `test/lean/negative/` | false theorems, `sorry` proofs and undeclared axioms are **never** reported verified |
| Import round-trip *(Phase 4, tag `lean`)* | `test/importer/` | `lean_backend.md` §6.3 |

Golden files are regenerated with `UPDATE_GOLDENS=1 dart test test/golden`.
The diff is then reviewed like code.

`dart_test.yaml` defines the tag `lean` for tests that need a Lean toolchain.
The default local run is `dart test -x lean`. CI runs everything.

The `lean` tests (`test/lean/build_lean_test.dart`) need a built Mathlib
workspace at the pinned revision. They find it exactly as `prooflang build`
does: from `PROOFLANG_LEAN_PACKAGES`, or automatically in
`<cache>/prooflang/mathlib-v4.36.0` (README "Requirements").

```sh
dart test -t lean
```

Test files may run in parallel (by default on half of the cores; CI uses all
of them): each builds in its own directory. The offline-verification tests
are split into several files (`offline_verify_*_test.dart`, sharing
`offline_fixture.dart`) so that their slow checks of Mathlib's reals run
side by side.

CI also splits each of its two suites, `-x lean` and `-t lean`, over several
runners (`dart test --total-shards`, `.github/workflows/ci.yml`). Together
the shards run every test once, and a new test needs no change there. To
repeat a failed shard here:

```sh
dart test -x lean --total-shards=3 --shard-index=1
```

Without a Mathlib they are **skipped, and reported as skipped**, never
passed. They cover the first-release acceptance (the benchmark and the
example project are fully verified, a no-op rebuild runs no Lean, and
`lake build` succeeds), the negative suite, and the std table check.

## 2. Benchmark

`example/benchmark/` holds 20 representative sources, numbered so they sort,
spanning the areas brief §16 requires:

| Area | Examples |
|---|---|
| Arithmetic | addition commutative, multiplication distributes, square nonnegative, sum of first n naturals, positive product |
| Logic | modus ponens, De Morgan, contrapositive, ∀/∃ duality, excluded-middle use |
| Functions | composition associative, injective composition, identity, square function definition |
| Sets | subset transitive, union commutative, intersection subset, set-builder evens |
| Algebra | monoid structure + ℕ instance, group identity uniqueness |

Phase 1 acceptance: all 20 parse with no diagnostics and round-trip.
Phase 3 acceptance (the first release): all 20 compile to Lean and are **verified**
(`lean_backend.md` §5), and the negative suite produces no false positives.

## 3. Performance benchmarks (Phase 3 onward)

- Front end (lex → parse → elaborate): at least 50k lines per second on the
  benchmark replicated 100×. Measured by `tool/bench_frontend.dart`.
- A no-op rebuild of the benchmark (nothing changed): under 1 s excluding Lake
  startup. This exercises the incremental cache.
- Results are recorded per release in `doc/benchmarks.md`. A regression greater
  than 20% must be explained in the changelog.

## 4. Acceptance criteria (first release, brief §16)

| Capability | Test evidence |
|---|---|
| Parser | goldens + round-trip + benchmark parse |
| Module and import system | `test/semantics/modules/` multi-file projects, cycle detection |
| Definitions and theorems | benchmark + semantic goldens |
| Basic dependent types | Π/Σ and subtype goldens through to Lean |
| Semantic analysis | resolution and ambiguity goldens |
| Typed IR | `IrValidator` passes on every elaborated benchmark module |
| Lean codegen | byte-exact Lean goldens |
| Lake integration | `lean`-tagged build of `example/prooflang_project` |
| Kernel verification | 20/20 benchmark verified, negative suite clean |
| Source mapping | Lean errors injected in tests map to the expected ProofLang spans |
| CLI | `test/cli/` per command |
