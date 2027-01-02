# ProofLang

**Express mathematics. Verify everything.**

ProofLang is a language for formal mathematics that reads close to
mathematics on paper. Its compiler, written in Dart, compiles it to
**Lean 4 and Mathlib**.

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

## What "verified" means

A theorem is **verified** only when a kernel accepted its proof, with no
`sorry` and no axiom beyond Lean's standard three (`propext`,
`Classical.choice`, `Quot.sound`) and those the project declares. Either
of two kernels can do the checking:
- **Lean's**, when `prooflang verify` builds the generated project with
  Lake;
- **ProofLang's own** (since 0.6.0), which re-checks a proof certificate
  down to Lean's `Init` with no Lean installed (`verify --offline`). The
  statement it checked must also link back to the ProofLang theorem by
  semantic hash, so a certificate cannot pass off a proof of a different
  statement.

Nothing else is trusted. The automation (strategies, search, the native
prover and tactics) only proposes proofs, for a kernel to check.

**Since 0.7.0, many proofs need no Lean to be found either.** `build
--native` proves a growing fragment itself, and certifies it for
ProofLang's kernel. It covers:
- arithmetic, and linear arithmetic over ℕ, ℤ and ℝ;
- ring identities and divisibility;
- logic and instance laws;
- a subset of Lean's tactics in `by:` blocks;
- induction over the project's definitions and inductive types, including
  indexed families (since 0.48.0), reflexive types (since 0.49.0) and
  mutual ones, with mutual definitions and mutual induction (since
  0.53.0), and nested ones through a project type (since 0.56.0) or
  through `List`, with parameters (since 0.59.0).

Every example project listed below, and the 44-obligation automation
benchmark, is proved this way in full. Anything outside the fragment
still needs Lean to find its proof
([`doc/independent_verification.md`](doc/independent_verification.md)).

## Status

Version 0.162.0. See [`doc/roadmap.md`](doc/roadmap.md) and
[`CHANGELOG.md`](CHANGELOG.md).

- **Phases 0–3, done:**
  - Phase 0, the specification.
  - Phase 1, the front end.
  - Phase 2, semantic analysis into a typed IR.
  - Phase 3, Lean 4 code generation and **kernel verification**.
- **Phase 4, the Lean importer:** theorems, definitions and whole modules,
  universe-polymorphic ones included, each import self-checked, with a
  Lean → ProofLang → Lean round-trip suite (2622 Mathlib modules,
  order, its bounds and extremal elements, intervals, bounded orders,
  orders with a bottom or top added, directed orders, covering, antichains,
  Galois connections, comparison,
  its homomorphisms (bounded ones too) and isomorphisms (of sets and
  subtypes too), lattice, complete lattice and lattice
  homomorphisms, disjointness and complements, monotonicity,
  Heyting and Boolean algebras, the symmetric difference,
  Boolean theory, equivalences and their constructions, equivalences of
  `Fin`, embeddings, sets, finite sets, multisets, their
  images, products, indexed unions and intersections and functions on
  them, options, sums, sigma types, successors, atoms, groups, their
  homomorphisms, subgroups and the order of an element, ordered monoids
  and groups, ordered fields, ring isomorphisms, units, divisibility, finite
  sums and products, numbers in any ring, floors, matrices and determinants,
  linear maps and equivalences, submodules, spans, bases, algebras, actions,
  ideals and quotients, subrings, subalgebras, polynomials and their roots,
  units, cosets, conjugation, endomorphisms, pointwise operations on sets,
  integers modulo `n`, tuples, extended naturals, parity, congruences,
  logarithms, square roots, primes, divisors, factorizations, binomial
  coefficients, the totient, filters, topology (neighborhoods,
  closure and continuity, bases, constructions, order and separation),
  uniform and metric spaces, compactness, infinite sums, norms, asymptotics,
  convexity, derivatives, trigonometry, real powers, measure theory, graphs,
  cardinals, ordinals, small types, dimension, categories, functors and
  limits, integrals, independence, inner products, order ideals, finite fields,
  Sylow subgroups, eigenspaces, complex numbers, Euclidean space, dual
  spaces, power series, polynomials in several variables, valuations,
  localization, quadratic forms, affine subspaces, free groups, analytic
  functions, relations, tensor products, direct sums, Galois extensions,
  seminorms, homeomorphisms, pullbacks, monoidal categories, categories of
  groups, rings and modules, homology, simplicial objects, closure operators,
  compact sets, number fields, probability and Haar measures,
  exact sequences, subobjects, sheaves, monoid and Lie algebras, spectra,
  Dedekind domains, bounded operators, the Gamma function, ultrafilters,
  probability kernels, countable sets,
  trigonometric and exponential functions, Fourier series, `Lᵖ` spaces,
  martingales, extended nonnegative reals, manifolds, elliptic curves, `p`-adic
  numbers, prime spectra, permutations, first-order structures,
  quaternions, homotopies, C⋆-algebras, semicontinuity, stopping times, shifts,
  convolutions, isometric actions, diffeomorphisms, Clifford and exterior
  algebras, root systems, resultants, Witt vectors, representations, modular
  forms, vector measures, affine schemes, triangulated categories,
  matroids, box integrals, coverings, partial homeomorphisms, ZFC sets, Krull
  dimension, tropical numbers, group homology, moments of random variables,
  connected and Lindelöf spaces, Hausdorff dimension, conditional independence,
  projective coordinates of elliptic curves, structure sheaves, spectral objects,
  matroid ranks, primitive recursion, immersions, formal concepts,
  Kan extensions, Coxeter groups, finite automata, tangent bundles, topological
  entropy, disintegration of kernels, differential equations, Turán's theorem,
  Gelfand duality, Kummer extensions, reductions of elliptic curves, bicategories,
  Baire spaces, differentiation of measures, Turing machines, Hilbert C⋆-modules,
  reflections, stochastic matrices, Euler products, functions of bounded
  variation, solvable groups, ramification, Vitali families, nuclei,
  symmetric polynomials, pseudofunctors, projective spaces, Gaussian laws,
  regulators of number fields, t-structures, valuation rings, functional
  calculus, Sobolev spaces, bialgebras, holomorphic functions, Polish spaces,
  flat morphisms, Gauss sums,
  lists, iteration and logic included, 183805 theorems, each
  kernel-verified through the generated Lean).
- **Phase 5, proof automation:** structured `have` proofs, `calc` chains,
  and the `induction`, `simplify`, `rewrite` and `search` strategies. The
  search finds the project's lemmas by the shape of their conclusion, and
  (since 0.50.0) Mathlib's through Lean's `exact?`, and replays the
  scripts it found. A benchmark pins what each strategy closes.
- **Phase 6, the standard library, started:** finite sets, NumberTheory,
  Analysis, functions, topology and matrices.

All 20 benchmark examples (23 proof obligations) are verified by Lean 4.36.0
with Mathlib `v4.36.0`.

## Requirements for verification

You need Lean via [elan](https://lean-lang.org/install), and a built Mathlib
at `v4.36.0`, meaning a Lake workspace that requires it and has run
`lake exe cache get`. One copy serves every project: about 3 GB once set
up, and leave about 8 GB free for the download.

Set it up with:

```sh
prooflang setup-mathlib            # into this platform's default folder (below)
prooflang setup-mathlib --list     # the folders it can use, numbered, with their state
prooflang setup-mathlib -i         # list them and ask (a number, or a folder of your own)
prooflang setup-mathlib --select 2 # into the 2nd folder of --list
prooflang setup-mathlib --dir PATH # anywhere else (it says how to point ProofLang there)
```

It writes a Lake workspace pinned to ProofLang's Mathlib, then runs `lake
update` and `lake exe cache get`. That downloads the prebuilt files, so
nothing is compiled. It also checks that Lean is installed (if not, it
prints the install command for your OS) and warns when disk space is
short. A folder that already holds the Mathlib is left as it is
(`--force` redoes it), a folder holding anything else (your own Lean
project, say) is refused unless `--force`, and `--dry-run` shows the steps
without running them. Afterwards it says which Mathlib `build` will use.

ProofLang uses the first Mathlib it finds:

1. `--lean-packages <workspace>/.lake/packages`
2. `$PROOFLANG_LEAN_PACKAGES`
3. `prooflang.toml`: `[lean] packages = "…"`
4. A cache folder named `prooflang/mathlib-v4.36.0`, checked automatically:

   | Platform | Folders checked, in order (the first is `setup-mathlib`'s default) |
   |---|---|
   | macOS | `~/Library/Caches`, then `$XDG_CACHE_HOME`, then `~/.cache` |
   | Linux | `$XDG_CACHE_HOME`, then `~/.cache` |
   | Windows | `%LOCALAPPDATA%` |

A cache folder holding a different Mathlib version is skipped with a note.
If nothing is found, `build` reports every folder it checked. Everything
except `build` and `verify` works without Lean.

## Usage

```sh
dart pub get

# Build and kernel-verify (needs Lean + Mathlib, see above)
dart run bin/prooflang.dart verify example/benchmark
#   ✓ verified  Benchmark.PositiveProduct.positive_product
#   …
#   20 modules, 23 obligations: 23 verified, 0 failed, 0 open

# Verify WITHOUT Lean: certify once (with Lean), then check the
# certificate anywhere with ProofLang's own kernel (doc/independent_verification.md)
dart run bin/prooflang.dart verify example/lean_to_prooflang/euler --certify
dart run bin/prooflang.dart verify example/lean_to_prooflang/euler --offline
#   note: 9263 declarations checked by the ProofLang kernel in …
#   4 modules, 18 obligations: 18 verified, 0 failed, 0 open (ProofLang kernel, no Lean; 18 …)
# The benchmark too, strictly: every obligation links to ProofLang
# (recursive definitions by proof, structures and laws since 0.12.0):
dart run bin/prooflang.dart verify example/benchmark --offline

# Build WITHOUT Lean: ProofLang proves its fragment itself
dart run bin/prooflang.dart build example/automation --native
#   Native: 44 proved without Lean, 0 need Lean (…)
# Again: since 0.47.0 the earlier build's proofs are reused, each checked by
# the kernel again (generated/native-cache/; --no-cache to prove afresh)
dart run bin/prooflang.dart build example/automation --native
#   Native: 44 proved without Lean, 0 need Lean, 44 from the cache (…)

# Why a proof failed: the failing claim, its goal and context, and what was
# tried there (natively: the prover's strategies, lemmas, rewrites; with
# Lean: the alternatives of `strategy automatic`), since 0.37.0
dart run bin/prooflang.dart build test/golden/explain --native --explain
#   explain Claims.steps — claim two (b < a): no native proof found
#     goal: a: ℕ, b: ℕ, h: a ≤ b, one: a ≤ b + 1 ⊢ b < a
#     tried: …
#   ✗ failed    Claims.steps — not proved natively (needs Lean): claim two (b < a): no native proof found
dart run bin/prooflang.dart verify test/golden/explain --explain
#   error[PL5001]: Lean, at claim two: `strategy automatic` did not close it (11 alternatives; …)

# Look at the Lean that is generated, or explain one declaration
dart run bin/prooflang.dart compile example/benchmark/05_positive_product.prooflang --target lean
dart run bin/prooflang.dart explain positive_product example/benchmark

# Import a Lean/Mathlib theorem as ProofLang (statement converted and
# self-checked; the proof cites the original), or a whole module
dart run bin/prooflang.dart import-lean Mathlib.Data.Nat.Prime.Infinite \
    --decl Nat.exists_infinite_primes
dart run bin/prooflang.dart import-lean Mathlib.Data.Nat.Dist --all -o Dist.prooflang

# Any command that runs Lean, at a lower CPU priority (macOS and Linux, since
# 0.150.0; elsewhere it warns and Lean runs as usual)
dart run bin/prooflang.dart verify example/benchmark --nice

# Check sources through the front-end phases only (parse, semantic, type)
dart run bin/prooflang.dart check example/benchmark
dart run bin/prooflang.dart check example/prooflang_project --format json
dart run bin/prooflang.dart check Main.prooflang --info   # also open obligations

# Look inside: tokens, AST, typed IR, dependencies, proof obligations
dart run bin/prooflang.dart inspect example/benchmark/05_positive_product.prooflang --format ast
dart run bin/prooflang.dart inspect example/benchmark/05_positive_product.prooflang --format ir
dart run bin/prooflang.dart inspect example/benchmark/19_monoid.prooflang --format obligations

# Work on what is left (since 0.51.0): the obligations the last build did
# not verify, with their goals and why; then a candidate proof for one,
# checked in a copy of the project and, with --apply, written into the source
dart run bin/prooflang.dart obligations example/automation --format json
dart run bin/prooflang.dart submit Automation.Search.pow2_ge_square_search \
    example/automation --strategy 'search(depth = 3, timeout = 30s)'
dart run bin/prooflang.dart submit <obligation-id> --by 'omega' --apply

# Find a lemma to cite (since 0.58.0): the theorems whose statement
# contains a pattern, `_` a hole; --lean searches a Mathlib module
dart run bin/prooflang.dart find '_ * _ > 0' example/benchmark
dart run bin/prooflang.dart find '_ < _ → _ ≤ _' --lean Mathlib.Order.Basic
```

`--format obligations` prints every goal as a readable sequent, for example
`a: ℝ, b: ℝ, h₁: a > 0, h₂: b > 0 ⊢ a * b > 0`, together with its IR. An
external tool or AI agent can work on a goal without reading Lean.

`obligations` does the same for a whole project, with each goal's last
verdict (Lean's records, else the last native build's), and lists only
what is not verified unless given `--all`. `submit` takes a candidate (a
`--strategy`, or `--by` tactics) for one obligation, named by its id or as
`Module.theorem`, and builds a copy of the project with it, with Lean or
`--native`. Only a kernel-checked verdict counts. `--apply` writes a
verified candidate into the source. A `by:` block checked natively is
never applied: the native prover may prove what the tactics did not, and
Lean may reject them. The JSON of both is pinned by
`test/golden/cli/obligations.json` and `test/cli/agent_commands_test.dart`.

## Examples: from Mathlib to ProofLang

Each example imports a Mathlib theorem with `import-lean`, re-proves it in
ProofLang with textbook definitions, and connects the two by a
kernel-checked bridge. Each is measured against a like-for-like plain Lean 4
proof.

- **Euclid's theorem**
  ([`example/lean_to_prooflang/euclid/`](example/lean_to_prooflang/euclid/COMPARISON.md)).
  The textbook definition of prime is proved equivalent to Mathlib's, and
  the two statements have the same semantic hash.
- **Euler's theorem**
  ([`example/lean_to_prooflang/euler/`](example/lean_to_prooflang/euler/COMPARISON.md)).
  Mathlib proves it through group theory. The ProofLang version uses the
  elementary residue argument, built on finite sets, products and set
  images, then derives Fermat's little theorem.
- **Inequalities over ℝ**
  ([`example/lean_to_prooflang/inequalities/`](example/lean_to_prooflang/inequalities/COMPARISON.md)).
  Nothing is imported here. Ring identities and linear and nonlinear
  inequalities, proved with Lean's `ring`, `linarith` and `nlinarith`,
  and again with `strategy automatic`. Since 0.22.0, all of them are also
  proved without Lean; since 0.43.0 with comparisons with quotients too
  (31 obligations).
- **Limits of real sequences**
  ([`example/lean_to_prooflang/limits/`](example/lean_to_prooflang/limits/COMPARISON.md)).
  ε–N convergence as a first course states it: sums, uniqueness,
  boundedness, the squeeze theorem and 1/(n+1) → 0. Since 0.23.0, all 6
  are also proved without Lean. Since 0.25.0, four of them are proved
  again with ProofLang's own `intro`, `obtain` and `use` steps and
  `strategy automatic`, with Lean and without; since 0.26.0 five, with
  `suppose` (by contradiction), `cases` and `split` too.
- **Continuity of real functions**
  ([`example/lean_to_prooflang/continuity/`](example/lean_to_prooflang/continuity/COMPARISON.md)).
  ε–δ continuity at a point: constants, the identity, linear functions,
  sums, compositions, and positivity near a point. All six theorems are
  proved twice, once with Lean tactic blocks and once with ProofLang's
  structured steps, using a common δ `min(δ₁, δ₂)` and a δ of
  `ε / (|m| + 1)`. Since 0.27.0, all 13 obligations are proved with Lean
  and also without it.
- **Derivatives of real functions**
  ([`example/lean_to_prooflang/derivatives/`](example/lean_to_prooflang/derivatives/COMPARISON.md)).
  ε–δ difference quotients, as a first course defines the derivative: of
  constants, the identity, linear functions and `x²`, and of sums and
  constant multiples; since 0.35.0 also continuity, the product rule and
  the chain rule with an affine inner function. Every quotient divides by
  `x − a`, which is only known to be nonzero. Since 0.35.0, all 19
  obligations are proved with Lean and also without it.
- **The completeness of the reals**
  ([`example/lean_to_prooflang/completeness/`](example/lean_to_prooflang/completeness/COMPARISON.md)).
  Mathlib's supremum by an extern: it bounds a set, is its least bound,
  has elements just below it, and a monotone bounded sequence converges to
  the supremum of its values; since 0.41.0 also the infimum, the supremum
  of a sequence, and `√2` as a supremum. All 16 obligations are proved
  with Lean, and since 0.44.0 all of them also without it (`√2` before
  needed Lean); `verify --offline` links them.
- **Real sequences, Cauchy and geometric**
  ([`example/lean_to_prooflang/sequences/`](example/lean_to_prooflang/sequences/COMPARISON.md)).
  A convergent sequence is Cauchy, a Cauchy (or convergent) sequence is
  bounded (since 0.45.0, by the largest of its first terms), and the
  geometric series converges to `1 / (1 − r)`, through the closed form of
  its partial sums and `rⁿ → 0`. All 15 obligations are proved with Lean
  and also without it, and `verify --offline` links them.
- **Series over ℝ**
  ([`example/lean_to_prooflang/series/`](example/lean_to_prooflang/series/COMPARISON.md)).
  Since 0.46.0: Mathlib's `Finset.sum` over `range(n)`, a telescoping
  sum, the geometric sum in closed form, `∑ 1/((k+1)(k+2)) = 1 − 1/(n+1)`
  and its limit, increasing partial sums, and the comparison test's
  bound. All 11 obligations are proved with Lean and also without it, and
  `verify --offline` links them.
- **Number theory over the integers**
  ([`example/lean_to_prooflang/integers/`](example/lean_to_prooflang/integers/COMPARISON.md)).
  Divisibility with negatives, parity, Euclidean division (`/` and `%`),
  congruences kept by `+`, `·` and powers, and Bézout's identity from
  Mathlib. The structured proofs give witnesses for `a ∣ b` and prove
  claims by steps of their own. Since 0.30.0, all its obligations are
  proved with Lean and also without it (24 since 0.31.0, with
  `congruent_pow` by an `induction` step).
- **Proofs by induction**
  ([`example/lean_to_prooflang/sums/`](example/lean_to_prooflang/sums/COMPARISON.md)).
  Sums defined by recursion (of the naturals, of the odd numbers, of the
  squares, of the powers of two), `n < 2ⁿ`, and Bernoulli's inequality
  over ℝ. The structured proofs use ProofLang's `induction` step, with a
  `zero:` and a `succ k, ih:` case. Since 0.31.0, all 12 obligations are
  proved with Lean and also without it.
- **Strong induction**
  ([`example/lean_to_prooflang/recursion/`](example/lean_to_prooflang/recursion/COMPARISON.md)).
  The Fibonacci numbers (`fib(n) < 2ⁿ`, with the hypothesis two steps
  back) and a prime factor of every number from 2 on, without Mathlib's
  lemma, and (since 0.33.0) the odd part of every number. The structured
  proofs use `induction n strong, ih:` and `cases n:` on a number's shape.
  Since 0.33.0, all 10 obligations are proved with Lean and also without
  it.
- **Structural induction on your own types**
  ([`example/lean_to_prooflang/trees/`](example/lean_to_prooflang/trees/COMPARISON.md)).
  Binary trees (leaves and size, mirroring) and lists of naturals (length,
  appending), with `induction t` and a block per constructor. Since
  0.34.0, all 12 obligations are proved with Lean and also without it.
- **Indexed families**
  ([`example/lean_to_prooflang/families/`](example/lean_to_prooflang/families/COMPARISON.md)).
  Since 0.48.0: vectors that carry their length in their type (counted
  length, a bound on the sum), and predicates defined by rules (an order,
  the even numbers), by induction on a vector or on a derivation. Since
  0.54.0 also a written-out vector, the head of a non-empty one, and
  `cases` on a vector of length 1. All 15 obligations are proved with Lean
  and also without it, and `verify --offline` links them.
- **Infinitely branching trees**
  ([`example/lean_to_prooflang/branching/`](example/lean_to_prooflang/branching/COMPARISON.md)).
  Since 0.49.0: a reflexive type (a node with one child per natural
  number), doubling and adding trees, and their sizes, by induction whose
  hypothesis at such a node holds of every child. All 10 obligations are
  proved with Lean and also without it, and `verify --offline` links
  them.
- **Trees and forests**
  ([`example/lean_to_prooflang/forests/`](example/lean_to_prooflang/forests/COMPARISON.md)).
  Since 0.53.0: two types defined together, functions defined together on
  them (sizes, sums, doubling), and theorems proved together by mutual
  induction. All 16 obligations are proved with Lean and also without it
  (since 0.55.0, the hand-written proofs that call each other too), and
  `verify --offline` links them.
- **Rose trees**
  ([`example/lean_to_prooflang/roses/`](example/lean_to_prooflang/roses/COMPARISON.md)).
  Since 0.56.0: a nested type (a node's children are a sequence of
  trees), with functions and theorems in pairs over a tree and over a
  sequence of trees. All 10 obligations are proved with Lean and also
  without it, and `verify --offline` links them.
- **Lists**
  ([`example/lean_to_prooflang/lists/`](example/lean_to_prooflang/lists/COMPARISON.md)).
  Since 0.59.0: `match` on ProofLang's `List` by `nil` and `cons`, and a
  rose tree with a label type parameter whose children are a `List` of
  trees; since 0.62.0 a `match` that does not recurse on it, and a pair of
  functions generic in the labels. All 15 obligations are proved with Lean
  and also without it, and `verify --offline` links them.

All of it is kernel-verified, and the comparisons are reported honestly.
ProofLang's statements and definitions read closer to the mathematics.
- **Hand-written.** With Lean `by:` proofs, neither example is shorter than
  plain Lean.
- **Automated.** Each example also has a version proved with ProofLang's
  automation, stating the same theorems (checked by semantic hash).
  - Euclid's is about a third shorter than the Lean baseline.
  - Euler's is not shorter, because its finite-product steps need specific
    Mathlib lemmas that automation does not find yet.

The tables in each COMPARISON.md are measured and pinned by tests.

[`example/automation/`](example/automation/README.md) measures each proof
strategy on its own. It pins which obligations each strategy closes,
including the ones it should not.

## The language at a glance

- **Declarations:**
  - `definition`
  - `theorem`, written inline or as `given:`/`prove:`
  - `structure` with `laws:`, and `class`, for instance search
  - `inductive`, with constructor patterns in `match` (and `_`), indexed
    families, reflexive types (`lim(f: ℕ → Ord)`) and `mutual inductive`
    groups
  - `mutual definition` and `mutual theorem` groups, whose members call
    and prove each other (a mutual induction by `strategy induction`)
  - `instance`, `law`, `axiom`, `coercion f`
  - `extern` and `extern class`, which name a Lean constant or class
- **Universes:** `Type(u)`, `Sort(max(u, v))`.
- **Parameters:** `x ∈ ℝ`, `h: x > 0` and `{α: Type}` (implicit). Unbound
  Greek letters are auto-bound as type variables.
- **Proofs:**
  - `strategy automatic`, `induction(on = n)`, `simplify(using = […])`,
    `rewrite(using = […])` or `search(depth, timeout)`
  - a verbatim Lean `by:` block
  - a structured proof made of `have` claims, each one justified
  - a `calc:` chain, each link justified
- **Notation:** `∀ ∃ ∃! λ ∧ ∨ ¬ → ↔ = ≠ < ≤ ∈ ∉ ⊆ ∪ ∩ × ∘ ∣ ∏ ∑`. Each has an
  ASCII alias (`forall`, `->`, `in`, `<=`, `union`, `prod`, `sum`, …).
- **Notation forms:**
  - set builder `{x ∈ S | P}` and set image `{f(x) | x ∈ S}`
  - relation chains `0 < x ≤ 1`, and binders `∀ ε > 0`
  - `∏ x ∈ S: f(x)`
  - `|x|`, `a[i]`, `p.1`, `n!`, `a ≡ b (mod n)`
  - `let x := v: body`
  - dependent types `(x: A) → B(x)`
- **Standard library:** the number types, `Set` and `Finset`, NumberTheory
  (`Prime`, `Coprime`, `ModEq`, `φ`, `choose`, …), limits (`Tendsto`,
  `atTop`, `nhds`), `Injective`/`Surjective`/`Bijective`, `Continuous`, and
  `Matrix` with `transpose` and `det`. Each entry is Mathlib's own
  definition.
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
