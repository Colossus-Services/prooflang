# Roadmap and implementation task breakdown

Deliverables 9 (phased roadmap) and 12 (task breakdown with dependencies).

**First release** means Phases 1 to 3, judged by the criteria in `testing.md` §4.
Every task below is tagged either **R1** (needed for the first release) or
**Later**. Nothing tagged Later is started before the R1 criteria are met.

## Phase 0: architecture and planning ✅

These documents: `architecture.md`, `language_spec.md`, `semantic_model.md`,
`type_system.md`, `ir_spec.md`, `lean_backend.md`, `proof_engine.md`,
`testing.md`, `risks.md`, `roadmap.md`.

## Phase 1: language foundation (R1)

| Task | Objective | Layer | Prereq | Output | Acceptance |
|---|---|---|---|---|---|
| 1.1 | Source model | `source/` | — | `SourceFile`, `SourceSpan`, `SourceLocation` | Unit tests pass, including code-point columns for multi-unit characters |
| 1.2 | Diagnostics | `diagnostics/` | 1.1 | `Diagnostic`, codes, `CompilerPhase`, text and JSON renderers | Rendering golden tests pass |
| 1.3 | Lexer + layout | `syntax/` | 1.2 | tokens, INDENT/DEDENT, aliases, raw tactics | `lexer_test` covers every alias pair and layout rule |
| 1.4 | AST | `ast/` | 1.1 | immutable nodes, visitor, structural equality, dump | Equality ignores spans |
| 1.5 | Parser | `syntax/` | 1.3, 1.4 | Pratt parser + declarations + recovery | Goldens pass; several errors reported per file |
| 1.6 | Printer | `ast/` | 1.4 | canonical ProofLang printer | Round-trip holds on all goldens and the benchmark |
| 1.7 | CLI `check` and `inspect` | `cli/` | 1.5 | `prooflang check`, `inspect --format tokens\|ast` | CLI tests: exit codes and phase labels |
| 1.8 | Benchmark sources | `example/` | 1.5 | 20 `.prooflang` files + an example project | All parse cleanly |

## Phase 2: semantic model and IR (R1) ✅

Status: done, except where noted. Every benchmark module and the example
project elaborate to typed IR with no diagnostics. The independent
`IrValidator` passes on all of them, and the equivalence suite pins which
sources share a semantic hash. Deviations from the plan:
- **2.3:** binary `.plir` deferred to 3.7, because only the build cache needs
  it. JSON decoding covers terms; declarations are decoded in Phase 4.
- **2.7:** auto-bound implicit type variables are not implemented yet
  (`type_system.md` §3). Unconstrained literals default to ℕ (or ℝ) instead of
  being an error.

| Task | Objective | Layer | Prereq | Output | Acceptance |
|---|---|---|---|---|---|
| 2.1 | IR nodes + validator | `ir/` | — | `ir_spec.md` §2–4 | Invariant tests |
| 2.2 | Canonical encoding + hash | `ir/` | 2.1 | `semanticHash` | Equivalence suite: equal and unequal pairs |
| 2.3 | IR JSON (+ binary) serialization | `ir/` | 2.1 | `.pl-ir.json`, `.plir` | Round-trip; version-skip test |
| 2.4 | Project + module system | `semantics/` | 1.5 | `prooflang.toml`, module graph, cycle detection | Multi-file tests |
| 2.5 | Std prelude v0 | `std/` | 2.1 | names, operator signatures, Mathlib names for numbers, sets, logic, functions | Table loads; `lean`-tagged `#check` |
| 2.6 | Name resolution + scopes | `semantics/` | 2.4, 2.5 | resolved references | Ambiguity and shadowing goldens |
| 2.7 | Type checker + inference | `types/` | 2.1, 2.6 | bidirectional checker, numeric coercions | Type goldens; benchmark elaborates |
| 2.8 | Elaboration to IR | `semantics/` | 2.7 | `IrModule` + obligations | Validator passes on the benchmark |
| 2.9 | `inspect --format ir\|dependencies\|obligations` | `cli/` | 2.8 | JSON output | CLI tests |

## Phase 3: Lean backend (R1, completes the first release) ✅

Status: done. All 23 obligations of the 20-file benchmark and all 4 of the
example project are **kernel-verified** (`prooflang verify` exits 0).

The negative suite never reports *verified* for:
- a false theorem
- a `sorry`
- a theorem with no proof
- a module whose import failed

A declared axiom is reported as an assumption. The details of what was built
are in `lean_backend.md` §5a.

Deviations:
- **3.2:** Lean is driven per module (`lean --json`), not through `lake build`.
  `lake build` of the generated project is tested separately.
- **3.3:** `search` fell back to the portfolio until Phase 5 (`PL4002`, now
  retired).
- **3.8:** none. `explain` shows the declaration's generated Lean, including
  the proof.

| Task | Objective | Layer | Prereq | Output | Acceptance |
|---|---|---|---|---|---|
| 3.1 | Toolchain pin + Lake project writer | `lean/` | — | `toolchain.dart`, generated lakefile | `lean`-tagged probe build |
| 3.2 | Lean codegen + source maps | `lean/` | 2.8 | `.lean` + `.map.json` | Byte-exact goldens |
| 3.3 | Proof engine v0 | `proof/` | 2.8 | `by:` pass-through, `automatic` (direct resolution + portfolio), open obligations | Unit tests with a fake oracle |
| 3.4 | Lake driver + Lean message mapping | `lean/` | 3.1, 3.2 | `PL5xxx` diagnostics at ProofLang spans | Injected-error tests |
| 3.5 | Axiom audit + verification records | `lean/` | 3.4 | `.prooflang/verification.json` | Negative suite: no false "verified" |
| 3.6 | CLI `build`, `compile --target lean`, `export-lean`, `verify` | `cli/` | 3.5 | commands | 20/20 benchmark verified |
| 3.7 | Incremental cache | `lean/`, `cli/` | 3.5, 2.2 | dependency-hash cache | No-op rebuild under 1 s |
| 3.8 | `explain` | `cli/` | 3.6 | statement + deps + Lean form | CLI test |

## Phase 4: Lean importer (Later), started

**Done: a minimal importer**, built for the Euclid example
(`example/lean_to_prooflang/euclid/`):
- the Lean-side exporter, `lib/src/importer/ProofLangExport.lean`
- reading the JSON into IR (`lean_to_ir.dart`)
- printing IR as ProofLang (`ir_to_prooflang.dart`)
- `prooflang import-lean <Module> --decl <name>`

Statements are converted at fidelity level 3. Proofs cite the original Lean
theorem. Every import is self-checked: the printed file is re-elaborated and
must reproduce the converted semantic hashes.

Supporting language additions: `extern`, relation binders and `import lean`.

**Done in 0.4.0:**
- **Definitions.** A definition whose body converts becomes a ProofLang
  `definition`. One that uses Lean's compiled recursion or matching
  (`brecOn`, `match_`, `rec`), or anything unsupported, falls back to an
  `extern`. A definition the prelude already provides is not redeclared.
- **Implicit parameters.** Externs and definitions keep implicit parameters
  as `{α: T}`, and instance parameters of prelude classes.
- **Whole modules.** `import-lean <Module> --all` imports every theorem and
  definition the module declares, skipping generated ones: equation lemmas,
  `match_` auxiliaries, functional-induction principles, instances and
  notation.
- **The round-trip suite.** `test/lean/import_roundtrip_test.dart` imports
  whole Mathlib modules (`Data.Nat.Dist`: 20 theorems, `Data.Nat.Factorial.
  Basic`: 71), and every theorem kernel-verifies through the generated Lean.

**Done in 0.5.0:**
- **Universe polymorphism.** Levels print as `Type(u)` / `Sort(max(u, v))`.
  `Mathlib.Logic.Function.Basic` imports 100 theorems, all kernel-verified.
- **`let`**, by substitution.
- **Classes outside the prelude**, as `extern class`. `Nat.Dist` now imports
  completely (21/21).
- **Bulk imports keep what checks.** `--all` drops, and reports, the
  declarations whose printed form does not re-elaborate to their meaning,
  with their dependents.
- Citations use `_root_.`, and disambiguated names keep their primes last.

**Done in 0.52.0:**
- **Partially applied relations and connectives** (`@Eq α`, `And p`),
  η-expanded.
- **Motives' types** (`(x: α) → q(x) → Prop`) print with their binders, so
  they read back as function types, not implications.
- **The front end** solves a dependent implicit argument by pattern
  unification (`Function.swap`'s `φ`), and takes a universe-polymorphic
  constant at another level.
- **Eliminators** (`casesOn`, `recOn`) and premises with implicit binders,
  which the generated Lean cannot state, are refused with their reason.
- **The round-trip suite** gains `Mathlib.Logic.Relation` (163 theorems), and
  `Mathlib.Logic.Function.Basic` imports 128 (100 before).

**Done in 0.57.0:**
- **The prelude's classes at any universe**, and implicit and instance
  arguments after the explicit ones filled, as Lean's are.
- **Refused**, as meaning something else in Lean: an extern's premise with
  implicit binders, an operator two instances in scope may provide, an
  operator at an instance built from the arguments.
- **The round-trip suite** gains `Mathlib.Order.Basic` (193 theorems; 33
  before), and `Mathlib.Logic.Function.Basic` imports 154 (128 before):
  602 theorems across five modules.

**Done in 0.60.0:**
- **Instances of classes outside the prelude** (`[SemilatticeSup α]`) as
  `extern class`, in a theorem's context and in its statement's
  quantifiers, so `max`/`min` (Mathlib's `⊔`/`⊓`) find them.
- **A theorem named like a prelude constant** (`Monotone.max`) keeps its
  namespace; **`Set` and `Finset` at any universe**.
- **Refused:** `max`/`min` at an instance built from the arguments, or one
  another binder in scope may provide.
- **The round-trip suite** gains `Mathlib.Order.Lattice` (91 theorems; 13
  before); `Mathlib.Logic.Function.Basic` imports 157, `Mathlib.Logic.Relation`
  167, `Mathlib.Order.Basic` 195: 702 theorems across six modules.

**Done in 0.61.0:**
- **Set builders** print (`{x: T | P}`); a declaration with no ProofLang
  spelling is dropped on its own in a bulk import (one stopped the whole
  import before).
- **Pairs** are `α × β`, their projections `p.1`/`p.2`; `List` and the
  pair projections at any universe; `outParam T` is `T`.
- **`imax` levels that reduce** (`imax u (v + 1)` is `max u (v + 1)`).
- **The round-trip suite** gains `Mathlib.Order.Monotone.Basic` (90
  theorems) and `Mathlib.Data.Prod.Basic` (35): 839 theorems across eight
  modules.

**Done in 0.63.0:**
- **Coercions whose types only instance search fixes** (`DFunLike.coe`,
  the order dual's `toDual`/`ofDual`; `Function.const β` given `β`
  alone): the application is ascribed its type, in ProofLang and in the
  generated Lean.
- **Refused:** an extern at one of two instance binders in scope, or at an
  instance built from the arguments, as operators are.
- **The round-trip suite:** `Mathlib.Order.Monotone.Basic` imports 123
  (90), `Mathlib.Logic.Function.Basic` 163, `Mathlib.Data.Prod.Basic` 41:
  882 theorems across eight modules.

**Done in 0.64.0:**
- **Quoted Lean names:** an extern's Lean name with a part that is no
  ProofLang identifier is a string (`extern BoolTrue → Bool =
  "Bool.true"`).
- **`autoParam T tac` and `optParam T d` are `T`.**
- **The round-trip suite** gains `Mathlib.Data.Bool.Basic` (64 theorems;
  9 before) and `Mathlib.Order.Defs.LinearOrder` (73);
  `Mathlib.Logic.Function.Basic` imports 165: 1021 theorems across ten
  modules.

**Done in 0.65.0:**
- **Transparent externs:** `extern … unfolds to body` states what a Lean
  constant unfolds to. The checker unfolds it where Lean would, and the
  generated Lean checks the claim with `rfl`. The importer writes these
  for the small definitions statements mention, and for `abbrev`s.
- **Unification:** a `∀` meets a `Π`, and a pattern over parameters (`?β x`
  against `α`) solves coercions' dependent result types.
- **The round-trip suite** gains `Mathlib.Logic.Equiv.Defs` (130 theorems;
  0.64.0 imported 56 and verified none). `Mathlib.Logic.Function.Basic`
  imports 183, `Mathlib.Order.Monotone.Basic` 139 (its order-dual
  statements) and `Mathlib.Order.Lattice` 99: 1187 theorems across eleven
  modules.

**Done in 0.69.0:**
- **Unification as Lean's:** a failed attempt is rolled back before the
  next way is tried; η; constant approximation for a coercion's result
  family at a value (`e.symm (e x) = x`, where only the `EquivLike`
  instance fixes it).
- **Implicit arguments:** a value of a type not known yet, applied, is a
  function (`default x`); an implicit argument's type is its solution's
  (`Eq.trans`'s `α`). The semantic hash η-reduces.
- **Printing:** a definition used bare (`Bijective(symm)`), a coercion
  applied further, and a coercion nested in another are ascribed their
  types; the Lean backend writes `(@default (α → β)) x` and
  `@uniqueElim α _ (fun _ => β)`.
- **The round-trip suite:** `Mathlib.Logic.Equiv.Defs` imports 167
  theorems (130 before) and 18 definitions, `Mathlib.Logic.Function.Basic`
  186 and `Mathlib.Order.Lattice` 103: 1231 theorems across eleven
  modules.

**Done in 0.71.0:**
- **The round-trip suite gains `Mathlib.Data.Set.Basic`** (298 theorems)
  **and Mathlib's `Logic.Basic`** (230; `Mathlib.Basic.Logic.Basic` in this
  Mathlib), measured first: 288 and 211 imported, and the second verified
  none, because one extern check (`hidden {α} {a : α} : α`) left `a` to
  Lean. Its generated check now writes `@hidden α a`.
- **Importing:** a set builder or `∃` over a predicate that is no λ, and a
  bare `setOf`, are η-expanded; an instance premise inside a statement
  (`[Nonempty α] → P`) stays an instance binder; an instance of a class of
  propositions built from the arguments (`invFun`'s `⟨a⟩`) is refused, as
  search does not build it; an implicit appearing only applied (`h : p w`)
  counts as unfixed, so the call is ascribed.
- **Checking:** `∈` over any collection with a `Membership` instance;
  classes of propositions and families of instances as instances; the
  expected type before the arguments where an implicit is applied;
  implicits fixed by a value's type at a declaration's own parameters;
  `a ∈ {x | P}` against `P` at `a`.
- **Printing:** `s ⊆ (e: T) → P` keeps its left side parenthesized (read
  back bare, `(e: T) →` is a Π binder).
- With these, `Mathlib.Logic.Function.Basic` imports 201 (and 8
  definitions), `Mathlib.Order.Basic` 213, `Mathlib.Order.Lattice` 107 and
  `Mathlib.Logic.Equiv.Defs` 25 definitions: 1792 theorems across thirteen
  modules.

**Done in 0.72.0:**
- **Instance projections unfold:** a class projection at a reducible
  instance built from a local instance binder, whose field is that
  binder's projection on the same carriers, imports as that projection
  (`⇑f` at `EquivLike.toFunLike x` is `EquivLikeCoe(f)`). Not at an
  instance built from the arguments (`Equiv.ord_def`), across a type
  synonym in any class argument (`toDual_sup`), or at a concrete instance
  (`⇑e` of an `Equiv`). Unfolded definitions are instantiated at the
  use's universe levels.
- With it, `EquivLike.toEquiv` checks: `Mathlib.Logic.Equiv.Defs` imports
  172 theorems and 26 definitions, 1797 theorems across thirteen modules.

**Done in 0.73.0:**
- **Unfolding where a shape is needed:** a hypothesis whose type unfolds
  to a function's is applied (`h: Surjective(f)` to `b`, `H:
  DecidableRel(r)`); the prelude's `Surjective` and `Bijective` unfold to
  Lean's definitions; an extern's unfolding inlines the reducible
  definitions it meets (`DecidableLE` → `DecidableRel` → `(a b) →
  Decidable (a ≤ b)`).
- **Universe levels:** a Π over a local type is at that type's universe,
  and sort levels compare up to `max` operand order (the `DecidablePred`
  mismatch of 0.71.0).
- **Lean's generated declarations** (`noConfusion`, `ctorIdx`,
  `congr_simp`, `hcongr_N`) are skipped.
- `Mathlib.Logic.Function.Basic` imports 205 theorems and 9 definitions:
  1798 theorems across thirteen modules.
- **Measured before choosing it:** of the 62 declarations of the suite
  that did not re-elaborate, universe levels explained 3 or 4, so level
  tracking stays below; unfolding at use was the largest fixable group.

**Done in 0.74.0:**
- `Prod.fst`/`Prod.snd` unapplied import as `λ p ↦ p.1`/`p.2`:
  `Mathlib.Data.Prod.Basic` imports 49 theorems.
- A coercion's result family solved by approximation keeps the other side
  as written (`toDual_sup`): `Mathlib.Order.Lattice` imports 111.
- 1810 theorems across thirteen modules.

**Done in 0.75.0:**
- **Explicit instances,** `f{i}(a, b)` (`language_spec.md` §5.3): an
  instance argument stated instead of found by search, also for `≤`,
  `<`, `max` and `min` (`le{i}(a, b)`). The importer states an instance
  search may miss (built from the arguments, one of two in scope, or
  classical) instead of refusing the declaration.
- `Mathlib.Order.Basic` imports 233 theorems, `Mathlib.Logic.Equiv.Defs`
  178, `Mathlib.Order.Lattice` 119, `Mathlib.Basic.Logic.Basic` 232 and
  `Mathlib.Logic.Function.Basic` 206: 1849 theorems across thirteen
  modules.

**Done in 0.76.0:**
- Lean's derived eliminators (`casesOn`, `recOn`, `below`, `brecOn`) are
  skipped as generated; a bare `Not` is `λ p ↦ ¬p`; an operator applied
  past its operands applies its result (`(f ∘ g)(x)`).
- 1855 theorems across thirteen modules.
- **Measured for the next versions:** 97 refusals before 0.76.0, 69
  after it (22 were the derived eliminators, now skipped, and 6 now
  import). Of those 69: re-elaboration failures (32, of which 8 are
  `Quotient`'s explicit `Setoid` parameter read back as an instance, and
  about 6 decidability instances), premises with implicit binders (24),
  eliminators used in a statement (7), and 6 single cases.

**Done in 0.77.0:**
- **Binder kinds** (`language_spec.md` §4.1): `∀ {x: α}:` and `∀ ⦃x:
  α⦄:` (ASCII `{{x: α}}`), Lean's implicit and strict-implicit `∀`; a
  parameter `(s: Setoid(α))`, explicit though its type is a class; an
  implicit parameter of a class type, `{ra: Setoid(α)}`, implicit, not an
  instance. The importer keeps premises with implicit binders instead of
  refusing them.
- 1868 theorems across thirteen modules.

**Done in 0.78.0:**
- A constant used as a function of its instance (`@Preorder.toLE α`)
  imports as `λ i: Preorder(α) ↦ PreorderToLE{i}`; the checker unfolds
  non-recursive definitions (`Order.Preimage`) and meets `¬p` with `p →
  False`.
- 1871 theorems across thirteen modules.

**Done in 0.79.0:**
- **Binder kinds completed:** implicit Π types (`{x: α} → β`, `⦃x: α⦄ →
  β`); a hypothesis of a `∀` or `→` type applies as a function; an
  expected implicit `∀ {a}:` introduces its λ, as in Lean.
- 1876 theorems across thirteen modules (36 refusals before it, 29
  after).

**Done in 0.80.0:**
- **Instances after a call,** `f(a){i}`: the instance parameters after
  the arguments, stated (`DecidableLE(α){i}`); the importer refuses no
  instance by its position any more.
- **A prelude `Decidable`,** so `DecidableEq(α)` unfolds to `(a, b: α) →
  Decidable(a = b)`.
- 1878 theorems across thirteen modules (24 refusals left).

**Done in 0.81.0:**
- An argument at a type synonym is ascribed with it (`(EquivRefl(α'):
  EquivPerm(α'))`), so an implicit solved from its type is Lean's, not
  the synonym unfolded.
- 1880 theorems across thirteen modules (21 refusals left).
- **Measured, not done:** the reductions of concrete structures the plan
  named for this version: a coercion through a concrete instance
  (`⇑(Equiv.refl α) a` as `a`: `Quot.congrRight`, and the two that
  depend on it in bulk) and a projection of a constructor (`PLift.down
  (PLift.up x)`: `Equiv.psigmaEquivSigmaPLift_apply`). The checker has no
  structure values or instance reduction to do them with.

**Done in 0.82.0:**
- **Implicit arguments by name,** `f{motive := m}` (`language_spec.md`
  §5.3), so eliminators import (`Eq.rec`, `Eq.ndrec`, `Eq.recOn`,
  `Option.rec`: all seven uses in the suite), written in Lean with every
  argument.
- A definition the bulk import's self-check rejects is imported again as
  an extern, as one whose body does not convert is (`Function.update`;
  `Quot.congrRight`, `LinearOrder.toLattice`, `Subtype.decidableLE`/`LT`,
  externs now, not refused; `Quotient.congrRight` a checked definition).
- 1887 theorems across thirteen modules (9 refusals left, measured).

**Done in 0.83.0:**
- `∈` at Lean's global `Membership` instances, `Option`, `List`, `Array`
  (`Function.injective_of_isPartialInv_right`).
- `\` at any type with an `SDiff` instance: one in scope, or Lean's
  pointwise one at a function type (`Pi.sdiff_def`, `Pi.sdiff_apply`).
- 1890 theorems across thirteen modules (6 refusals left).

**Done in 0.84.0:**
- Externs and definitions are printed in dependency order, so a
  definition the self-check rejects is an extern even when its type
  mentions another imported definition (`Relation.SymmGen.decidableRel`,
  `Quot.congrLeft`).
- 1890 theorems across thirteen modules (4 refusals left: `Nat.factorial`,
  by design; `Equiv.setSubtypeComm_apply`, structure projections; and the
  two below).
- **Measured, not done:** `Equiv.piUnique_symm_apply` (a bare
  `uniqueElim` whose implicit family only the instance holes would fix)
  and `Equiv.psigmaEquivSigmaPLift_apply` (a projection of a constructor,
  in Remaining).

**Done in 0.85.0:**
- Projection externs, `extern … projects field N of Ctor`. The checker
  and the semantic hash reduce a projection applied to its constructor,
  as Lean does (`PLift.down (PLift.up x)` is `x`), and Lean checks the
  claim with `rfl`. `import-lean` writes the clause for Lean's projection
  functions (`Equiv.psigmaEquivSigmaPLift_apply`).
- 1891 theorems across thirteen modules (3 refusals left).
- **Measured, not done:** `Equiv.setSubtypeComm_apply`. Its statement
  holds a kernel projection `h.1` of a proof of `∃` inside a λ. The
  importer would have to unfold set-builder membership to find the `∃`'s
  arguments.

**Done in 0.86.0:**
- An import states by name the implicit arguments nothing else fixes
  (`uniqueElim{ι := α, α := β}`), where no ascription can be printed
  because the constant's type at its arguments holds an instance left to
  Lean (`Equiv.piUnique_symm_apply`). Every theorem of
  `Mathlib.Logic.Equiv.Defs` imports.
- 1892 theorems across thirteen modules. Two refusals are left:
  `Nat.factorial`, by design, and `Equiv.setSubtypeComm_apply`.

**Done in 0.87.0:**
- Four more modules in the round-trip suite: `Mathlib.Data.Option.Basic`
  (44 theorems), `Data.Sum.Basic` (52), `Logic.Function.Iterate` (40 of
  41) and `Data.Sigma.Basic` (35, and 4 definitions).
- `∈` at an `Option` is `x = some a` to the checker, as Lean defines it.
  A bounded quantifier also meets its unbounded form. That covers the
  five `Option` theorems refused at first.
- 2063 theorems across seventeen modules. Three refusals are left:
  `Nat.factorial`, by design; `Equiv.setSubtypeComm_apply`; and
  `Function.Iterate.rec_zero`, where `f^[0] a` is `a` only by unfolding
  `Nat.iterate`'s recursion.
- **Measured, not in the suite:** `Mathlib.Logic.Equiv.Set` imports 33
  theorems and refuses 68. `Mathlib.Data.Set.Image` imports 152 and
  refuses 162. Nearly all of those refusals are self-check mismatches,
  each of which needs a look of its own. These two modules are the next
  coverage targets.

**Done in 0.88.0:**
- Recursive externs, `extern … unfolds to match n: …` with arms that
  mention the extern. The checker unfolds one only where its match
  reduces (`NatIterate(f, 0, x)` is `x`), and Lean checks each arm with
  `split <;> rfl`. The exporter sends a structurally recursive
  definition's equation lemmas, from which `import-lean` writes the body.
- `Function.Iterate.rec_zero` imports: every theorem of
  `Logic.Function.Iterate` (41).
- 2064 theorems across seventeen modules. Two refusals are left:
  `Nat.factorial`, by design, and `Equiv.setSubtypeComm_apply`.

**Done in 0.89.0:**
- `Mathlib.Logic.Equiv.Set` in the round-trip suite: 68 theorems and 8
  definitions (33 in 0.88.0).
- `setImage(f, s)` and `finsetImage(f, s)` are functions, so an import's
  image of a function that is no λ reads back (26 of the module's
  refusals).
- Membership in Lean's set operations is their predicate: `insert`,
  singletons and complements at `Set`, and transparent externs unfolded
  under `∈` (`SetRange`, `SetUniv`, `SetPreimage`). That covers 9 more.
- 2132 theorems across eighteen modules.
- **Left in `Logic.Equiv.Set`, measured (27):**
  - `∈` at an instance built from the arguments (4).
  - `x ∈ t \ s` (sdiff): the unifier cannot tell a `Set`'s from a
    `Finset`'s, whose membership is no definitional `∧` (1; done in
    0.91.0).
  - `SetEquivOfEq`'s proof argument, a `∀` against a Π over pattern
    metavariables (4); a subtype's predicate solved as a constant λ (2);
    `Injective(f)` against its unfolding under `Nonempty(α) →` (1); an
    `Equiv` coercion applied through a family that is no function type (1).
  - 14 whose hashes differ with no checker error (`Equiv.image_monotone`,
    `Equiv.Set.univ_apply`, `ofLeftInverse` and its lemmas), each needing a
    look of its own.

**Done in 0.90.0:**
- `Mathlib.Data.Set.Image` in the round-trip suite: 308 of its 312
  theorems (152 in 0.88.0). 0.89.0's two changes cover most of them.
- An extern the importer declares for a constant a prelude entry stands
  for, at the entry's type (`Set.image` applied short), hashes as the
  entry, as the elaborator reads it (`Prelude.identityOfExtern`, shared).
  That covers the 18 theorems mentioning `Set.image f` unapplied.
- 2440 theorems across nineteen modules.
- **Left in `Data.Set.Image`, measured (4):** a subtype's coercion
  ascribed at `Subtype` where Lean's type is `Set.Elem`
  (`Subtype.coe_image_of_subset`, `preimage_val_subset_preimage_val_iff`),
  `Quotient.mk'`'s range (`Set.range_quotient_mk'`), and an instance at a
  subtype of a range (`Set.rangeSplitting_strictMono`).

**Done in 0.91.0:**
- Membership in `∪`, `∩` and `\` of sets is its predicate, read where the
  left operand is shown to be a `Set` (the unifier is told cheap types,
  `typeOfTerm`). `Logic.Equiv.Set`: 69 theorems (its `x ∈ t \ s`
  refusal).
- 2441 theorems across nineteen modules.

**Done in 0.92.0:**
- Stated instances are elaborated when Lean synthesizes them (once their
  class's first argument is known), and a constant pattern solution is
  typed by its metavariable. `Logic.Equiv.Set`: 77 theorems;
  `Data.Set.Image`: 309.
- 2450 theorems across nineteen modules.
- **Left in `Logic.Equiv.Set`, measured (17 theorems):**
  - `Equiv.Set.union'` (a definition, and what uses it): its canonical
    form equals Lean's, so a constant it mentions hashes differently on
    the two sides; not traced yet.
  - The definition `ofLeftInverse` and its three lemmas: each imports
    alone, so only the bulk import refuses them, through a dependency.
  - As in 0.89.0: `SetEquivOfEq`'s proof argument (4), a subtype's
    predicate solved as a constant λ (`insert_symm_apply_inl`, `_inr`),
    `∈` at an instance built from the arguments (4), and
    `sigmaPreimageEquiv`'s symmetric lemmas and `self_comp_ofInjective_symm`
    (3).

**Done in 0.93.0:**
- `Mathlib.Data.Set.Function` in the round-trip suite: all 300 theorems
  and its definition.
- An operator applied short is η-expanded (`Membership.mem s`), and
  `?p(t)` against `t ∈ s` is solved as Lean's first-order approximation
  solves it. `Data.Set.Basic`: 4 definitions (`Set.Nonempty.some`).
- 2750 theorems across twenty modules.

**Done in 0.94.0:**
- Parameters hash canonically; `∀ (h: C):` is an explicit binder over a
  class; a coercion of `Equiv.refl` (or its inverse) is the identity;
  `Injective` unfolds; a λ outrunning its expected type is elaborated
  after the call meets it, as Lean postpones it.
- `Logic.Equiv.Set`: 84 theorems and 9 definitions; `Logic.Equiv.Defs`:
  30 definitions (`Quotient.congrRight`). 2757 theorems across twenty
  modules.
- **Left in `Logic.Equiv.Set` (9):** `∈` at an instance built from the
  arguments (4, refused by the importer); a subtype's predicate solved as
  a constant λ (`insert_symm_apply_inl`, `_inr`); an `Equiv`'s coercion
  through a family that is no function type (`self_comp_ofInjective_symm`);
  and `sigmaPreimageEquiv`'s symmetric lemmas (2, hash only).

**Done in 0.95.0:**
- Output parameters recorded: `import-lean` keeps Lean's `outParam` in an
  extern class's parameters (`outParam(T)`, read and hashed as `T`), and a
  stated instance is given once the class's inputs are known, as Lean's
  rule is, instead of 0.92.0's first-argument approximation (kept for a
  class with no mark: the prelude's, or a hand-written one). Not
  `semiOutParam` (an input to Lean's search) nor an instance binder's
  mark. No suite count changed.

**Done in 0.96.0:**
- An instance at a type family applied to bound variables
  (`Set.instMembership (β i)`) is the one search finds, so the importer
  drops it rather than refuse it as built from the arguments. A computed
  index (`β (⇑e a)`) still counts: the re-elaboration would solve `β` by
  higher-order unification.
- `Data.Set.Prod`, the 21st module: 206 theorems and 2 definitions. Left
  (2): `toPullbackDiag`'s lemmas, self-check mismatches.
- `Logic.Equiv.Set`: 86 theorems (`univPi_apply_coe` and its inverse).
  Left (7): `rangeSplittingImageEquiv`'s 2, at an instance built from the
  arguments; the constant λ, coercion and `sigmaPreimageEquiv` cases of
  0.94.0. 2965 theorems across 21 modules.

**Done in 0.97.0:**
- An over-applied function whose type is a family not known yet (a
  coercion's `?β f`) is a dependent function's, `(x: ?A(f)) → ?C(f, x)`,
  solved as a pattern over local arguments (`φ(x, y)` gives `λ f ↦ (b:
  β) → (a: α) → φ(a, b)`, not `β → α → φ(x, y)`); an argument that is no
  local drops the dependency. A coercion of an equivalence takes its
  family from `Equiv`'s instance first (`λ _ ↦ B`), as Lean's search
  fills `DFunLike`'s `outParam`s.
- Instantiation β-reduces as Lean's: an assigned metavariable applied
  (`instantiateMVars`), and a call's argument where a later parameter's
  type applies it (`instantiateForall`).
- `e.symm.symm` meets `e` (Lean's `Equiv.symm_symm` is `rfl`).
- A module's theorem whose level no sort determines (`Equiv.ulift_symm_
  down`) tries the original's cite at `0` there first (`first | exact
  ….{0, _} … | exact …`, the bare cite where the level stays), where Lean was left
  a universe metavariable. An extern theorem's such level is still
  refused: its uses are ProofLang terms, which state no level.
- `Logic.Equiv.Basic`, the 22nd module: 127 theorems and 16 definitions.
  Left (10): a concrete equivalence's definition to unfold
  (`sigmaAssocProd`'s 4, `piCongrSigmaFiber_apply`,
  `sigmaSubtype_symm_apply_coe_snd`) and 4 mismatches each needing its
  own look.
- `Logic.Equiv.Set`: 87 theorems and 10 definitions
  (`self_comp_ofInjective_symm`, `Equiv.Set.sep`). 3093 theorems across
  22 modules.

**Done in 0.98.0:**
- A coercion of any bundled map (`Equiv`, `OrderHom`, `RelHom`,
  `RelEmbedding`, `RelIso`, `OrderEmbedding`, `OrderIso`,
  `Function.Embedding`) takes its `α` and family from the map's instance,
  at each argument and after the last, in both directions (a stated
  family solves `F`'s arguments).
- `import-lean`: a map whose declared type is a synonym (`OrderIso`) is
  ascribed at the unfolded type Lean's coercion has (`RelIso(…, ≤, ≤)`),
  a local's too.
- The Lean backend: a project definition or imported extern at implicit
  and instance arguments only is in `@` form whatever its implicits (a
  hand-written extern or class field as before), and a Lean constant a
  declaration of the project would
  capture, in the module's namespace or an enclosing one, is `_root_`-
  qualified (Mathlib's `id` beside an imported `OrderHom.id`).
- `Order.Hom.Basic`, the 23rd module: 257 theorems and 17 definitions.
  Left (6): a subtype's predicate solved as a constant λ, a coercion
  through `RelEmbedding.toEmbedding`, `ofUnique`'s 3 at `Preorder.toLE`'s
  `≤`, and a `sizeOf` lemma. 3350 theorems across 23 modules.

**Done in 0.99.0:**
- A comparison's right side is elaborated at its left side's type when
  both are single terms and that type is known and no number type, as
  Lean's postponed constraints make it: `Subtype.mk ↑b h`'s predicate is
  the expected subtype's, not a constant λ.
- A coercion of a forgetful map's image (`f.toRelEmbedding`,
  `f.toEmbedding`, `f.toEquiv`, …) meets the coercion of its argument,
  Mathlib's `coe_to…` lemmas being `rfl`.
- `Logic.Equiv.Set`: 89 theorems (`insert_symm_apply_inl`, `_inr`).
  `Order.Hom.Basic`: 258 (`equivEmbeddingSurjective_apply`). 3353
  theorems across 23 modules.

**Done in 0.100.0:**
- A projection whose structure value is itself a projection of a
  constructor reduces (`⟨a, ⟨b, c⟩⟩.2.1` is `b`), in the checker and the
  semantic hash, as Lean's `whnfCore`.
- `import-lean`: an equivalence written out (a definition whose value is
  `Equiv.mk` applied, `Equiv.sigmaEquivProd`) unfolds to it, its
  auxiliary proofs (`…._proof_1`) and constructor imported as opaque
  externs; the exporter sends such a value up to 20000 characters. An
  extern only an unfolding needs is dropped unreported when it does not
  read back.
- The checker: the coercion of an equivalence written out is its
  function applied (its inverse under an odd number of `symm`s), also as
  a projection's structure value; the prelude's `p.1`, `p.2` reduce at a
  pair; pair literals meet component by component.
- `import-lean`: a map whose declared type at its arguments is not
  Lean's `F` as written is ascribed with it (a `@[simps]` lemma's reduced
  `F`).
- `Logic.Equiv.Basic`: 131 theorems. `Order.Hom.Basic`: 259. 3358
  theorems across 23 modules.

**Done in 0.101.0:**
- The checker: an operator (`a ≤ b`, `a < b`, `≥`, `>`, its instance
  left to Lean's search) meets its form at a stated instance search finds
  from the context (`le{PreorderToLE{p}}(a, b)`), not a constant one; two
  forms meet only at the same instance.
- `import-lean`: an argument whose declared type is a synonym, at a
  parameter whose type mentions implicits (`RelIso(r, s)`), is ascribed
  with that type at Lean's arguments.
- `Order.Hom.Basic`: 262 theorems (`OrderIso.ofUnique`'s 3). 3361
  theorems across 23 modules.

**Done in 0.102.0:**
- The checker: the prelude's `min` and `max` meet `min{i}`, `max{i}`
  (Lean's `Min.min`, `Max.max`) at an instance search finds from the
  context, as the operators do.
- The checker: an operator's form meets the operator (or function) only
  while no other local instance may provide it at its type (0.101.0's
  rule accepted `le{PreorderToLE{p}}` beside a `PartialOrder`, whose
  `≤` Lean's search takes instead). A class outside the prelude counts
  unless it is one of propositions or operator-free (`SizeOf`,
  `Unique`); which of its ancestors it extends is not tracked, so this
  refuses more than Lean would.
- `Order.Hom.Lattice`, the 24th module: 115 theorems. Left (9): the
  `dual_symm_apply_toFun` lemmas (`OrderDual`'s instance swaps `min` and
  `max`), `LatticeHom.coe_comp_inf_hom`, `_sup_hom` and their primed
  forms, and `Pi.evalLatticeHom`'s 2. 3476 theorems across 24 modules.

**Done in 0.103.0:**
- The checker: `max` at `OrderDual(α)` meets `min` at `α` (and `min`
  `max`), as Mathlib's dual instances define them; a bundled map's
  coercion at an instance left to search meets its structure's `toFun`
  (`⇑f x` and `SupHom.toFun f x`); and two theorems applied whose
  statements are propositions by their form and unify are equal (proof
  irrelevance).
- The importer: a function passed at another synonym than its
  parameter's type at Lean's implicits is ascribed with the parameter
  (`⇑f : OrderDual(α) → OrderDual(β)` as `InfHom.mk`'s `toFun`), and an
  argument of a synonym type at an implicit that is a variable is
  ascribed with it. The Lean backend states such an argument with `show`
  at its parameter's type.
- `Order.Hom.Lattice`: 118 theorems (the `dual_symm_apply_toFun`
  lemmas). `Logic.Equiv.Set`: 91. `Data.Set.Image`: 312, every theorem.
  3484 theorems across 24 modules.

**Done in 0.104.0:**
- The importer: a class-typed implicit that no later explicit
  parameter's type nor the result type mentions is left to Lean as an
  instance is (`InfHomClass.map_inf`'s `{Min α}`), unless Lean's value is
  a local or search may miss it; and a call with explicit arguments
  names its implicits where no type can be ascribed
  (`PiEvalLatticeHom{α := α}(i)`).
- The checker: a named implicit is β-reduced where its parameter is
  applied.
- `Order.Hom.Lattice`: 122 theorems; `Logic.Equiv.Basic`: 17
  definitions (`sigmaAssocProd`). 3488 theorems across 24 modules.

**Done in 0.105.0:**
- The importer: a numeral whose instance mentions only what its type
  does (`(0 : Fin (n + 1))`) is read, as search at that type builds it
  again.
- The Lean backend: an imported extern given a family implicit as a λ
  is written in `@` form (`Fin.insertNth`'s `α`).
- `Logic.Equiv.Fin.Basic`, the 25th module: 63 theorems and 4
  definitions. 3551 theorems across 25 modules.

**Done in 0.106.0:**
- The checker: an argument at another parity of `OrderDual`s than its
  parameter's type is refused where the function's type compares the
  parameter by `≤`, `<`, `≥` or `>` (`h(a, b)` of `h: (x: α) → (y: α) → x
  ≤ y` at `a, b: OrderDual(α)`, Lean's `≤` at `α`, which the checker read
  at the order dual), unless the call's expected type compares it at the
  parameter's type. The six `Order` modules import as before.

**Done in 0.107.0:**
- The checker: `Nat.succ` of a numeral is its value (`Fin(Nat.succ(
  Nat.succ(0)))` is `Fin(2)`); two numerals of one value are equal where
  their types unify; `Fin.succ` of a numeral is the next one; and a call
  whose type has `Nat.succ` of an unsolved length meets the expected type
  first, as Lean's elaborator does.
- `Logic.Equiv.Fin.Basic`: 64 theorems (`finTwoArrowEquiv_symm_apply`).
  3552 theorems across 25 modules.

**Done in 0.108.0:**
- The importer: a numeric coercion (`↑n`, the IR's `IrCoe`) prints as an
  ascription, `(n: ℤ)`, a numeral inside at its own type (`((3: ℕ):
  ℝ)`); an extern's unfolding is converted under the extern's own
  parameter names.
- `Logic.Equiv.Fin.Basic`: 66 theorems (`Int.divModEquiv`'s 2). 3554
  theorems across 25 modules.

**Done in 0.109.0:**
- The language: an instance binder in a Π type, `[i: C] → β` (Lean's `[i
  : C] → β`), which a use leaves to instance search. The importer prints
  an instance Π in that form. 3554 theorems across 25 modules
  (unchanged).

**Done in 0.110.0:**
- The checker: `Nat.succ(?n)` against a `Nat.succ` meets it part by part
  (`?n := Nat.succ(0)`, as Lean's unifier solves it), not as the numeral
  from its value. `Logic.Equiv.Fin.Basic`: 67 theorems
  (`Fin.preimage_apply_01_prod'`). 3555 theorems across 25 modules.
- Measured: elaborating `=`'s right side alone first, as Lean's `binop%`
  does, recovers nothing more; left out.

**Done in 0.111.0:**
- The importer: one of the module's own instances, at a type that
  mentions a definition the import redefines, is not left to search (`⊥`
  at `{a // IsComplemented a}`, the copy `Imported.IsComplemented` in the
  generated Lean, where Lean keys the module's instances at the
  original's). It is stated where it can be, refused where it cannot.
- `Order.Disjoint`, the 26th module: 140 theorems and 3 definitions.
  3695 theorems across 26 modules.

**Done in 0.112.0:**
- The importer: a definition the module's own instances are keyed on
  (`IsComplemented`, through `Complementeds`) is imported as the Lean
  constant, an extern with its unfolding, not a ProofLang copy at whose
  types Lean's search finds none of them.
- `Order.Disjoint`: 154 theorems, every one. 3709 theorems across 26
  modules. 5 more definitions (`Equiv.sigmaCongrRight`, `OrderHom.comp`,
  …); 0.111.0's check of an instance at a copy's type removed.
- Measured and left out: letting an extern's unfolding mention the
  module's own definitions (the copies), which failed in Lean.

**Done in 0.113.0:**
- `Logic.Embedding.Basic`, the 27th module (`α ↪ β`): 67 theorems, every
  one, and 12 definitions. 3776 theorems across 27 modules.
- Measured and left out: `Fin 2`'s `prodEquivPiFinTwo_apply`
  and `_symm_apply`, with every step listed below for them. Adding the
  definitions an unfolding mentions as externs of their own (with their
  unfoldings), and unfolding a non-recursive extern applied to fewer
  arguments than its parameters, lose nothing. `Fin.elim0` reaches the
  import only if the exporter also sends the values of the definitions
  the declarations use directly, and that lost `Order.Hom.Lattice`'s
  `mk_le_mk` and `mk_le_mk_2`. With all of it the two lemmas still fail:
  `Matrix.vecEmpty`'s unfolding at `Sort (u+1)` brings a universe level
  of its own that the checker cannot tie to the statement's `u`, since
  ProofLang constants carry no levels (see the last items below).

**Done in 0.114.0:**
- The exporter: a kernel projection in a declaration's type is exported
  as its function's application (`h.1` as `Exists.fst h`, `s.1` as
  `Sigma.fst s`), Lean solving its implicit arguments. The checker: a
  bounded `∀` meets a Π (`∀ a ∈ S: P` is `(a: α) → a ∈ S → P`), the type
  of a λ proving it. `Data.Set.Basic`: 300 theorems, every one
  (`Equiv.setSubtypeComm_apply`). 3777 theorems across 27 modules.
- Measured: no module of the suite refuses a theorem for an `imax`
  level, so nothing was done for it. `Equiv.sigmaSigmaSubtype_apply`'s
  projections now convert; its `cast` (`eqRec_eq_cast`'s auxiliary proof,
  an eliminator) still refuses it.

**Done in 0.115.0:**
- The IR: an order relation keeps the type it compares at (`IrBinary.at`,
  Lean's `α` in `@LE.le α _ a b`), through substitution, out of equality
  and the hash. The checker: two relations meet only where their types
  agree `OrderDual` for `OrderDual`, compared where a compound type's
  order is built from a part's (a Π's codomain, `α → OrderDual(α)`
  against `α → α`; a product's components); a call's result whose relation would be
  read at another type once written out is refused, read through
  arithmetic (`x + c ≤ y`) and once the declaration's types are solved.
  This replaces 0.106.0's check of each argument. No count changes.

**Done in 0.116.0:**
- The 28th and 29th modules, `Order.Hom.Set` (order isomorphisms of
  sets and subtypes, 38 theorems, every one) and `Order.Compare` (`cmp`,
  `Ordering.Compares`, 36 theorems, every one). For the first, the
  checker: `≤` recorded at `Set(T)` meets `⊆`, which is Mathlib's
  `Set.instLE` and what the importer reads it as (`OrderIso(Set(α), β)`
  unfolds to a `RelIso` of `≤`); the importer: an order relation at an
  instance search builds again from the carrier and the declaration's
  sole local instance at its type is the relation (`≤` at `Set.Elem s` by
  `Subtype.instLE` of the only `Preorder α`), where 0.105.0 allowed only
  what the carrier mentions. 3851 theorems across 29 modules.

**Done in 0.117.0:**
- The importer: an operator's instance built from a local instance at
  another type than the carrier (`Foo.instLE (Preorder.toLE x)` at
  `Foo.Sub α P`, `P : α → Prop`) is stated (`≤`, `<`) or refused (other
  operators) beside a second local instance at that type that may
  provide its class, where the competing-binder check compared binders at
  the carrier only; a second binder the instance uses too, and an
  instance family at the type its head gives, count. A class outside the
  prelude counts unless a proposition, or `Unique` or `Inhabited` beside
  a prelude family's class (`OrderIso.prodUnique`'s `[Unique β]`). No
  count changes.
- Measured for the next modules (Lean's theorems without equation
  lemmas; bulk imports whose self-check passes, not yet verified by
  Lean): `Data.Set.Lattice.Indexed` 160 of 160, `Data.Set.Lattice.Image`
  118 of 118 (`Data.Set.Lattice` itself is now a deprecated module that
  only imports its parts), `Order.Bounds.Basic` 305 of 306
  (`isLeast_sdiff`), `Order.Max` 100 of 104, `Order.BoundedOrder.Basic`
  114 of 119 (`IsBot.rec`, `IsTop.rec`, `Pi.bot_apply`, `Pi.top_apply`
  refused), `Order.Hom.Bounded` 96 of 100 (`BoundedOrderHom.mk.sizeOf_spec`
  refused).

**Done in 0.118.0:**
- The 30th and 31st modules, `Data.Set.Lattice.Indexed` (indexed unions
  and intersections of sets, 160 theorems, every one) and
  `Data.Set.Lattice.Image` (their images and preimages, 118 theorems,
  every one), with no importer change. 4129 theorems across 31 modules.

**Done in 0.119.0:**
- The 32nd and 33rd modules, `Order.Bounds.Basic` (bounds, least and
  greatest elements, `IsLUB`, 306 theorems, every one) and `Order.Max`
  (maximal and minimal elements, 100 theorems, every one written: Lean's
  other 4 are generated `inst…` instances of proposition classes, which
  the exporter leaves out). The importer: `SDiff.sdiff` is `\` only at a
  set, a `Finset`, a function type, or a local `SDiff` instance (or a
  local family's member); elsewhere the extern
  (`isLeast_sdiff`'s co-Heyting `a \ b`). 4535 theorems across 33
  modules.

**Done in 0.120.0:**
- The 34th and 35th modules, `Order.BoundedOrder.Basic` (`⊥`, `⊤`,
  bounded orders, 114 of 116) and `Order.Hom.Bounded` (bounded order
  homomorphisms, 96 of 97). The printer: a constant of implicit and
  instance parameters only, applied past them (`Pi.bot_apply`'s `(⊥ : ∀
  i, α i) i`), is that constant ascribed its function type, then
  applied (only where its result is a parameter given a Π: not a `Set α`
  result). The importer: a binder whose class arguments begin with an
  extern instance's, of a class the instance passes through (`B :
  OrderBot α`, beside the `A` that `⊥` is projected from, directly or
  through `BoundedOrder.toOrderBot`), competes for it. 4745 theorems
  across 35 modules.
- Left out: `OrderBot.ext_bot`, `OrderTop.ext_top` (`[hA : PartialOrder
  α] (A : OrderBot α) [hB : PartialOrder α] (B : OrderBot α)`): `⊥` at
  `A` is now stated, but its own `LE α` instance is left to search, which
  could take `hB`'s; the self-check refuses it. Stating an instance's
  instance arguments in turn would import them (before, both read `⊥`,
  which Lean's check rejected).
- Left out: `BoundedOrderHom.mk.sizeOf_spec`, a generated lemma whose
  proof fields' sizes (`sizeOf` at `instSizeOfDefault` of a proposition)
  do not read back (`OrderHom.mk.sizeOf_spec`, with no proof field to
  size, imports); and `IsBot.rec`, `IsTop.rec`, definitions with no
  ProofLang spelling (a local applied to an implicit argument no explicit
  one follows).

**Done in 0.121.0:**
- The 36th and 37th modules, `Order.Interval.Set.Basic` (intervals
  `Set.Icc`, `Set.Ioi`, …, 277 theorems, every one written: Lean's other
  10 are generated `inst…` instances, `Set.instNoMaxOrderElemIci` and
  the like) and `Data.Set.Finite.Basic` (finite sets, `Set.toFinset`, 155
  theorems: every one written but the 4 below; Lean's 2 `congr_simp`
  lemmas and 2 generated instances are not written). The printer:
  Lean's `Finset.filter (fun x => P) s`, the prelude's `filter`, which
  has no name to be called by, is the builder
  `{x ∈ s | P}`, which the elaborator reads back as that filter
  (`Set.Finite.toFinset_setOf`, `toFinset_ofPred`). 5177 theorems across
  37 modules.
- Left out: `Multiset.finite_toSet`, `Multiset.finite_toSet_toFinset`
  (`{x | x ∈ s}` at a multiset `s`: the checker reads `∈` as at a set),
  `Set.Finite.subtypeEquivToFinset_apply_coe` and its `symm` (an `Equiv`
  between subtypes, coerced, does not read back).
- Measured for the next modules: `Order.Bounds.Image` 101 of 101,
  `Order.CompleteLattice.Defs` 58 of 58.

**Done in 0.122.0:**
- The 38th and 39th modules, `Order.Bounds.Image` (bounds of images, 101
  theorems, every one) and `Order.CompleteLattice.Defs` (`sSup`, `iSup`,
  complete lattices, 58 theorems, every one). The printer: a binder named
  as an outer one is primed, so an import never shadows (an ascribed
  type's binders are the extern's own, `bddAbove_pi`'s `x`). 5336
  theorems across 39 modules.
- Measured for the next modules (theorems imported, their self-check
  passing): `Order.WithBot` 310, `Order.CompleteLattice.Basic` 294,
  `Order.Heyting.Basic` 215, `Order.SymmDiff` 167,
  `Order.Interval.Set.LinearOrder` 159, `Data.Set.Insert` 105,
  `Order.BooleanAlgebra.Basic` 100, `Order.Monotone.Monovary` 88,
  `Data.Set.Subsingleton` 80, `Order.Directed` 74,
  `Order.GaloisConnection.Basic` 71, `Order.GaloisConnection.Defs` 62,
  `Order.CompleteLattice.Lemmas` 44, `Order.BooleanAlgebra.Defs` 11. Lean
  verifies the 294, and 309 of the 310: `WithTop.le_coe`'s `≤` at
  `WithTop α` of an `o : Option α` prints `o ≤ …`, which Lean reads at
  `Option α`.

**Done in 0.123.0:**
- `OrderBot.ext_bot` and `OrderTop.ext_top` (left out in 0.120.0), so
  `Order.BoundedOrder.Basic` has every theorem written, 116. The
  importer: a class argument at an extern's class-typed implicit parameter
  that nothing printed fixes (`OrderTop.toTop`'s `{LE α}`) is not
  compared between competing binders, so `A` and `B : OrderTop α` at two
  orders are each stated (`OrderTopToTop{A}`); and that implicit is left
  to Lean, which has it from the stated instance's type. 5338 theorems
  across 39 modules.

**Done in 0.124.0:**
- The 40th and 41st modules, `Order.CompleteLattice.Basic` (suprema and
  infima, 294 theorems) and `Order.WithBot` (`WithBot`, `WithTop`, 310
  theorems), none refused. The importer: `≤` or `<` at a type headed by
  another constant than its first operand's own
  (`WithTop.le_coe`'s `o : Option α` at `WithTop α`) states its instance,
  since written plainly Lean reads it at the operand's; `≥` and `>` there
  are refused. A reducible synonym (`Set.Elem s`, a `Subtype`) is no other
  type, as for Lean's instance search. 5942 theorems across 41 modules.

**Done in 0.125.0:**
- The import self-check compares the types order relations compare at
  (`IrBinary.at`), which the semantic hash leaves out, reducible synonyms
  unfolded: a relation Lean has at `WithTop α`, written so that it reads
  at `Option α`, is refused (before, only Lean's check rejected it).
  Nothing in the suite is.
- The 42nd to 44th modules, `Order.GaloisConnection.Defs` (62 theorems),
  `Order.GaloisConnection.Basic` (71) and `Order.CompleteLattice.Lemmas`
  (44), none refused. 6119 theorems across 44 modules.

**Done in 0.126.0:**
- `\` at a local `SDiff` instance beside other instances imports: as `\`
  beside a prelude class, which provides none, and as the extern at its
  instance (`SDiffSdiff{i}(a, b)`) beside a class outside the prelude. In a
  definition's body or an unfolding it always states the instance.
- The 45th to 48th modules, `Order.Heyting.Basic` (215 theorems),
  `Order.SymmDiff` (168), `Order.BooleanAlgebra.Defs` (11) and
  `Order.BooleanAlgebra.Basic` (100), none refused. 6613 theorems across
  48 modules.

**Done in 0.127.0:**
- The prelude's list constructors read by their qualified names
  (`List.cons(a, List.nil)`, as imports print them), and `∈` at a
  `Multiset`: 4 theorems more, 2 of them `Data.Set.Finite.Basic`'s
  `Multiset.finite_toSet` and `Multiset.finite_toSet_toFinset`, left out
  since 0.121.0.
- The 49th to 53rd modules, `Order.Interval.Set.LinearOrder` (159
  theorems), `Data.Set.Insert` (107), `Order.Monotone.Monovary` (88),
  `Data.Set.Subsingleton` (80) and `Order.Directed` (74), none refused.
  7123 theorems across 53 modules.

**Done in 0.128.0:**
- The Lean backend: a hypothesis written with an ascription has
  parentheses of its own before an arrow. Lean read `(StrongLT a b : Prop)
  → q` as binders, which dropped the hypothesis, so a false theorem could
  be verified. Found by `Order.Antichain`'s `IsWeakAntichain.eq`, whose
  cite Lean rejected; none in the suite before it.
- The 54th to 63rd modules, `Order.Monotone.Defs` (100 theorems),
  `Data.Set.Lattice.Bounded` (157), `Order.Cover` (179),
  `Order.BooleanAlgebra.Set` (237), `Order.Interval.Set.UnorderedInterval`
  (88), `Data.Set.Pairwise.Basic` (90), `Order.RelIso.Basic` (195),
  `Order.Minimal` (175), `Order.ConditionallyCompleteLattice.Basic` (123)
  and `Order.Antichain` (94), none refused but `RelIso.Basic`'s 8. 8561
  theorems across 63 modules.
- Left out of `Order.RelIso.Basic`: `RelHom.mk.sizeOf_spec` and its
  `RelEmbedding` and `RelIso` siblings (a numeral at an instance built from
  the arguments), and `RelIso.coe_fn_mk`, `RelIso.ofBijective_coe` and
  three `swapEquiv_symm_apply` (a written-out morphism's coercion does not
  read back).

**Done in 0.129.0:**
- An imported definition's `≤`, `<`, `max` and `min` state their local
  instance (`IsTop`, `Monotone`), as `\` does since 0.126.0.
  The checker unfolds such a definition to the plain operator where its
  instance is the one search finds, stated or left to search.
- A definition that builds an instance but is not registered as one
  (`IsSimpleOrder.linearOrder`) is stated, not left to a search that does
  not find it: `Order.Atoms`' definition `lattice` failed in Lean, and with
  it the whole module.
- A module's own definitions that its instances' instance hypotheses
  mention stay Lean's constants (`Order.succ`, in `[∀ a, Decidable (succ a
  = a)]`), as those of the instances' conclusions do since 0.112.0: 8
  theorems of `Order.SuccPred.Basic` failed in Lean.
- The 64th to 74th modules, `Order.SuccPred.Basic` (239 theorems),
  `Order.Atoms` (177), `Algebra.Group.Defs` (30), `Algebra.Group.Basic`
  (443), `Algebra.Group.Hom.Defs` (264), `Algebra.Ring.Parity` (105),
  `Algebra.Order.Monoid.Unbundled.Basic` (396),
  `Algebra.Order.Group.Unbundled.Basic` (277), `Data.Nat.ModEq` (110),
  `Data.Nat.Log` (73) and `Data.Int.ModEq` (86). 10761 theorems across 74
  modules.
- Left out: 6 of `Algebra.Group.Hom.Defs` (`*.mk.sizeOf_spec`), 6 of
  `Algebra.Ring.Parity` (`Even.mul_left`, `Even.mul_right` and 4 casts), 4
  of `Data.Nat.ModEq` (`Nat.ModEq`, which the prelude provides, and 3
  casts), 5 of `Data.Int.ModEq` (casts and `Int.gcd_a_modEq`), and 4 of
  `Order.Atoms` (`SetLike.covBy_iff` and its primed form, `isAtom_iff`,
  `isCoatom_iff`: `∈` where two instances may provide it).

**Done in 0.130.0:**
- The prelude's `Filter`, `atTop`, `nhds` and `Tendsto` at a type of any
  universe; `s ∈ f` at a filter, whose members are sets; `⊆` between two
  lists or two multisets; `finsetFilter(p, s)`, `Finset.filter` by name.
- `atTop`, `nhds`, `Continuous` and `ContinuousAt` take an instance in
  braces, stated by an import where search may take another.
- The checker does not read a definition's order left to search as the plain
  `≤` where the order at a compound type could be built from either of two
  others.
- The 75th to 79th modules, `Order.Filter.Basic` (335 theorems, none
  refused), `Data.Finset.Basic` (128), `Data.Finset.Insert` (122),
  `Data.Finset.Card` (152) and `Data.List.Basic` (212). 11710 theorems
  across 79 modules.
- Left out, 33: 13 about `Finset.cons` and `Finset.disjUnion`, which take a
  proof; `toFinset` of a list's or a multiset's `∩` and `∪` (4);
  `Finset.filter_notMem_eq_sdiff` (`\` where two instances may provide it);
  `Finset.exists_of_one_lt_card_pi` (a numeral at an instance built from
  the arguments); the 2 equations of `Finset.strongDownwardInduction`; and
  12 of `Data.List.Basic`, 11 of them about `l[i]`, `l[i]?` or `l[i]!`.

**Done in 0.131.0:**
- Generated Lean imports the topology of each number type a module takes a
  limit or continuity at, and those of pairs and functions.
- `verify --offline` links `⊆`, `∪` and `∩` between finite sets, and `≤`,
  `max` and `min` between sets or finite sets; an import writes the former
  between finite sets too, and the checker reads a finite set's `≤` as `⊆`
  where the two meet (`Finset.mapEmbedding`'s order embedding).
- An imported constant named like a prelude one it is not is renamed
  (`rootPrime`, `rootNhds`).
- The 80th to 87th modules: `Topology.Basic` (44 theorems),
  `Topology.Neighborhoods` (80), `Topology.Closure` (145),
  `Topology.Continuous` (65), `Topology.ContinuousOn` (170),
  `Topology.NhdsWithin` (129), `Topology.ClusterPt` (78) and
  `Data.Nat.Prime.Defs` (64). 12485 theorems across 87 modules.
- Left out, 14: 6 of `Topology.ContinuousOn` about `Fin.cons`, `snoc` and
  `insertNth` (a numeral at an instance built from the arguments), and 8 of
  `Topology.NhdsWithin`, 6 about membership at a subtype's coercion and 2
  with `inferInstance`.

**Done in 0.132.0:**
- An import writes Lean's `Finset.prod` and `Finset.sum` as `∏ x ∈ s: f(x)`
  and `∑ x ∈ s: f(x)`, and by name at a function that is no λ
  (`finsetProd(s, f)`, `finsetSum(s, f)`).
- The 88th to 103rd modules: `Algebra.BigOperators.Group.Finset.Basic` (283
  theorems), `Algebra.Order.BigOperators.Group.Finset` (178),
  `Algebra.BigOperators.Ring.Finset` (36), `Algebra.BigOperators.Intervals`
  (55), `Data.Nat.Choose.Sum` (16), `Data.Nat.Totient` (44),
  `Data.Nat.GCD.Basic` (57), `Data.Nat.Prime.Basic` (55),
  `Data.Nat.Choose.Basic` (57), `Data.Nat.Sqrt` (34),
  `Algebra.Divisibility.Basic` (55), `Algebra.Ring.Basic` (46),
  `Algebra.GroupWithZero.Basic` (80), `Algebra.Group.Units.Basic` (146),
  `Algebra.Group.Even` (42) and `Algebra.Group.Commute.Basic` (50). 13719
  theorems across 103 modules.
- Left out, 43: 21 casts of ℕ or ℤ into any ring (`Nat.cast_sum`,
  `add_pow`), and 4 casts of a term whose type the importer does not find
  (`Int.alternating_sum_range_choose`); 14 where two instances may provide
  an operator that cannot state its own (`+`, `*`, `^`, `-`, `|x|`, `0`,
  `1`); `Finset.prod_eq_fold` and its sum (an instance parameter of a class
  that cannot be named); `Finset.prod_congr_set` and its sum (read back with
  another meaning).

**Done in 0.133.0:**
- A finite filter or image at a decidability instance that Lean's search
  does not find is refused with the reason: the earlier of two that decide
  the same, itself, applied or inside another instance, or one of a
  constant predicate. An `if` and an extern at such an instance are still
  left to Lean's check.
- An imported definition that a theorem's statement gives as an instance
  argument, not registered as an instance (`Filter.monad`), stays the Lean
  constant, an extern.
- The 104th to 120th modules: of `Data.Finset`, `Image` (155 theorems),
  `Filter` (26), `Lattice.Basic` (78), `Lattice.Fold` (221), `SDiff` (60),
  `Disjoint` (33), `Range` (25), `Union` (46), `Powerset` (48), `Prod` (71),
  `Max` (104) and `BooleanAlgebra` (62); of `Order.Filter`, `Map` (196),
  `Tendsto` (68), `Bases.Basic` (130), `AtTopBot.Basic` (82) and `Prod`
  (100). 15224 theorems across 120 modules.
- Left out, 48: 33 read back with another meaning, most of them about
  `Finset.disjiUnion` and `Finset.cons`, `atTop` and `atBot` at an interval
  as a type, a `FilterBasis`'s members, and `Finset.max` and `min` under
  `toDual` and `ofDual`; 6 where two instances may provide an operator that
  cannot state its own (`\`, `0`, `1`); 3 at a `∈` whose instance is built
  from the arguments; 3 at a decidability instance, above; 2 that mention a
  private Mathlib theorem; and `Finset.fold_disjiUnion` (an instance
  parameter of a class that cannot be named).

**Done in 0.134.0:**
- An instance search cannot find is stated: one an operation on instances
  gives (`t₁ ⊓ t₂`, `⊤`, `⨅ i, t i` of topologies), or a member of a family
  whose class does not mention its index (`t i`). An instance parameter that
  is itself a family (`[∀ i, TopologicalSpace (Y i)]`, given `fun i =>
  generateFrom (g i)`) is checked too.
- In the generated Lean, such a family is an implicit parameter, and a
  quantifier over a set of instances types its variable.
- Every word of Lean 4.36.0's and Mathlib v4.36.0's grammar is quoted as a
  name, and a quoted name is found by the axiom audit and offline.
- `atTop` is ascribed its type where nothing else gives it, and a stated
  instance's implicit is named where the instance's type is written
  otherwise.
- A local whose type unfolds to a `∀` with a hidden variable is applied
  without it. `Finset.disjiUnion`'s theorems are still refused: next they
  need `x ∈ ↑s` read as `x ∈ s` for a finite set.
- An extern in `Sort(max(u, v + 1))` is checked at its universes, and an
  auxiliary theorem that ties two universes is refused.
- The 121st to 135th modules: of `Topology`, `Bases` (131 theorems),
  `Constructions` (228), `Inseparable` (168), `Order` (182),
  `Order.IntermediateValue` (126), `Order.OrderClosed` (184),
  `Separation.Basic` (186) and `Separation.Hausdorff` (96); of
  `Order.Filter`, `Extr` (155), `Lift` (71) and `IsBounded` (104); of
  `Data`, `Fintype.Card` (87), `List.Chain` (82), `List.Nodup` (71) and
  `List.Rotate` (88). 17195 theorems across 135 modules.
- Left out, 62: 23 read back with another meaning, most of them about an
  element of a list at an index, `∪` and `∩` of lists, the empty list and
  `Quotient`s; 15 about `Fin.cons` and the like, whose numerals are at an
  instance built from the arguments; 9 at a `∈` whose instance is; 12 where
  two instances may provide an operator that cannot state its own (`+`, `0`,
  `1`, `\`, `|x|`, `∈`); 2 that give `inferInstance` (an instance parameter
  of a class that cannot be named); and one that applies a local to a hidden
  argument alone (`Fintype.induction_subsingleton_or_nontrivial`).

**Done in 0.135.0:**
- `∈` through Mathlib's `SetLike`: at a type with an instance of it in scope,
  and at an extern of one of its types of subobjects, told by a list of Lean
  names (`language_spec.md` §5.2). `∪` and `∩` at a multiset and a list.
- `x ∈ ↑s` is `x ∈ s`, and an unknown finite set met with `↑s` is `s`: not
  beside a local `Membership`, or a second `SetLike`, at the type of `s`.
- The importer's check of `∈`'s instance compares it with `Membership` and
  `SetLike` instances alone, and takes one the collection's type fixes.
- A local whose type is a definition that unfolds to a `∀` with a hidden
  variable is applied with `@` in the generated Lean.
- The 136th to 150th modules: of `Data.Multiset`, `ZeroCons` (99 theorems),
  `AddSub` (83), `MapFold` (77), `UnionInter` (73), `Filter` (74) and `Bind`
  (68); of `Data`, `Set.Card` (261), `Finset.Sups` (178) and `Finset.NAry`
  (96); of `Algebra.Group`, `Subgroup.Defs` (141), `Subgroup.Basic` (290),
  `Subgroup.Lattice` (155) and `Submonoid.Operations` (330); of
  `GroupTheory`, `OrderOfElement` (360) and `Index` (291). 19804 theorems
  across 150 modules, 33 of them new in ten modules already there.
- Left out, 87: 22 at a natural number read as one of `ℕ∞` or of any ring; 21
  at an instance built from the arguments or that search does not find, most
  of them a subgroup's own arithmetic (`Subgroup.coe_mul`); 4 where two
  instances may provide an operator (`|x|`, `-`, `⁻¹`);
  `Multiset.fold_bind` (an instance parameter of a class that cannot be
  named); and 39 read back with another meaning: 13 where `x ∈ powers a` reads
  as `∃ n, a ^ n = x` (`finEquivPowers_apply`), the rest most of them about
  `HasMemOrInvMem`, `SubgroupClass.inclusion`, `Subgroup.closure_induction`
  and equations of equivalences.

**Done in 0.136.0:**
- `(n: R)` casts a natural number or an integer into any type Lean casts it
  to (`language_spec.md` §5.2): at an ascription only, by closed lists of the
  classes and types that give the cast. A cast's operand states its type in
  the generated Lean wherever its own text does not tell it.
- `Matrix(m, n, α)` and `transpose` at any universes, a matrix applied to its
  indices, and `det` in Lean's argument order, so that it takes braces.
- An imported constant whose implicit argument no explicit one tells is
  written `@f …` in the generated Lean.
- The importer's check of instances no longer takes a `Fintype` for a rival
  of a decidable equality, and compares `|x|`'s with lattices and additive
  groups alone.
- The 151st to 168th modules: of `Data.Nat.Cast`, `Basic` (19 theorems),
  `Defs` (19), `Order.Basic` (14) and `Order.Ring` (6); of `Data.Int.Cast`,
  `Basic` (16) and `Lemmas` (58); of `Algebra.Order`, `Floor.Ring` (162),
  `Floor.Semiring` (74), `Field.Basic` (148) and `GroupWithZero.Basic` (298);
  of `Algebra`, `BigOperators.Fin` (152), `GroupWithZero.Associated` (117)
  and `Ring.Equiv` (154); `NumberTheory.Divisors` (121) and
  `Data.Nat.Factorization.Basic` (82); of matrices, `Data.Matrix.Basic`
  (119), `Data.Matrix.Mul` (177) and
  `LinearAlgebra.Matrix.Determinant.Basic` (85). 21695 theorems across 168
  modules, 70 of them new in thirteen modules already there.
- Left out, 178: 77 read back with another meaning, most of them about linear
  maps and equivalences (`LinearEquiv`), a list's elements by index, `Fin(n +
  1)` and `Quotient`s; 39 at a numeral that is a variable (`OfNat.ofNat n`);
  57 where two instances may provide an operator (`0`, `1`, `*`, `-`, `+`,
  `^`, `|x|`, a cast, a sum); 3 at an instance built from the arguments; and
  2 at a numeral or a product applied to more arguments
  (`Matrix.two_mul_expl`).

**Done in 0.137.0:**
- The importer names an implicit argument that comes after an explicit one
  and that nothing else gives, `LinearEquiv(σ){σ' := σ'}(M, M₂)`
  (`language_spec.md` §5.3), and a class's implicit beside the instances
  stated by position. It leaves a class's implicit out where an explicit
  argument's type gives it.
- An implicit parameter that is a proof is a hypothesis in an import, as the
  elaborator reads it (`LinearEquiv.symm`'s `{re₁}`).
- An instance bound by a statement's `let` or `have` is stated; a proof so
  bound, and a theorem that proves a class but is not registered as an
  instance, are no longer left to search.
- The generated Lean ascribes a function used as a value with no explicit
  argument, writes `@f …` where only an input of a class mentions an
  implicit, and does not ascribe a type whose own type fixes nothing.
- The 169th to 192nd modules: of `Algebra.Module`, `LinearMap.Defs` (117
  theorems), `LinearMap.End` (46), `Equiv.Defs` (101) and `Equiv.Basic`
  (115); of `Algebra.Module.Submodule`, `Defs` (54), `Lattice` (61), `Ker`
  (45), `Map` (109), `LinearMap` (27) and `Range` (64); of `LinearAlgebra`,
  `Span.Defs` (98), `Span.Basic` (123), `Pi` (66), `Prod` (138),
  `Quotient.Basic` (43), `Basis.Defs` (84), `LinearIndependent.Defs` (106)
  and `LinearIndependent.Basic` (50); of `Algebra.Algebra`, `Defs` (43),
  `Basic` (60), `Hom` (99) and `Equiv` (173); `Algebra.Group.Action.Defs`
  (151) and `GroupTheory.GroupAction.Defs` (107). 23808 theorems across 192
  modules, 33 of them new in four modules already there.
- Left out, 92: 44 read back with another meaning, most of them stated through
  a coercion's unfolding (see Remaining); 35 at an operator, a numeral or a
  sum whose instance is built from the arguments (`f + g` of linear maps); 6 at
  one that is not registered (`Set.neg`); 3 at `DomMulAct`'s instances; 2 with
  a local applied to an implicit argument alone; 1 where two instances may
  provide `*`; and 1 at a numeral that is a variable.

**Done in 0.138.0:**
- `∈` at a `Subalgebra` and nine more of Mathlib's types with a global
  `SetLike` instance (`language_spec.md` §5).
- `(n: R)` at a `Polynomial(R)`, from ℤ only where the semiring it is over is
  a ring's, and at a `WithBot(R)` or `WithTop(R)`, from ℕ alone.
- An instance beside another of a class it passes through is compared by the
  class's inputs, not its output parameters, so `r • x` at one of two
  algebras is stated (`IsScalarTower.Algebra.ext`).
- A constant with a universe level its type does not mention
  (`Small.{w, v} (α : Type v) : Prop`) is refused.
- The 193rd to 228th modules: of `RingTheory.Ideal`, `Defs` (20 theorems),
  `Basic` (24), `Lattice` (13), `Span` (74), `Maximal` (28), `Prime` (27),
  `Operations` (200), `Maps` (190), `Quotient.Defs` (20), `Quotient.Basic`
  (14) and `Quotient.Operations` (100); of `RingTheory`,
  `PrincipalIdealDomain` (67), `Finiteness.Basic` (61), `Noetherian.Basic`
  (44) and `Coprime.Basic` (140); of `Algebra`, `Ring.Hom.Defs` (99),
  `Ring.Subring.Basic` (151), `Ring.Subsemiring.Basic` (147),
  `Algebra.Subalgebra.Basic` (151), `Algebra.Subalgebra.Lattice` (128),
  `Algebra.Tower` (54), `Field.Basic` (45), `CharP.Defs` (60),
  `Polynomial.Basic` (213), `Polynomial.Eval.Defs` (141),
  `Polynomial.Degree.Defs` (115), `Group.Equiv.Defs` (178),
  `Group.Units.Defs` (162), `Group.Submonoid.Defs` (85),
  `Group.Submonoid.Basic` (61), `Group.Prod` (130),
  `GroupWithZero.Units.Basic` (114) and `BigOperators.Group.Finset.Defs`
  (122); `GroupTheory.Coset.Basic` (86), `GroupTheory.QuotientGroup.Defs`
  (89) and `LinearAlgebra.BilinearMap` (66). 27227 theorems across 228
  modules.
- Left out, 226: 154 read back with another meaning (see Remaining); 33 at an
  operator or numeral whose instance is built from the arguments (a quotient
  group's own `*`); 14 at a numeral that is a variable; 12 where two
  instances may provide one; 11 at one that is not registered (`Set.mul`);
  and 2 about `Small`.

**Done in 0.139.0:**
- An operator, a written numeral or a cast at an instance search may miss is
  imported with the instance stated (`language_spec.md` §5.3): one that is
  not registered (`Set.mul`), one built from the arguments, or one beside a
  rival. It was refused, and still is by `verify --offline` without
  `--trust-elaboration`.
- Beside a rival, every instance inside the stated one is stated too, as
  `instHMul`'s own `Mul(G)` does not show that a `Group(G)` provides it; and
  so is `inv(a)`'s beside a second group.
- A definition of the project is given its family of types in Lean, as an
  extern is (`Fin.insertNth_rev`).
- The 229th to 258th modules: of `Algebra`, `Group.Pointwise.Set.Basic` (340
  theorems), `Group.Pointwise.Set.Scalar` (140),
  `Group.Pointwise.Finset.Basic` (438), `Group.Action.Pointwise.Set.Basic`
  (124), `Group.Submonoid.Pointwise` (73), `Group.Subgroup.Pointwise` (122),
  `Order.Group.Pointwise.Bounds` (50), `Order.Group.Pointwise.Interval`
  (250), `Module.Submodule.Pointwise` (46), `Module.Submodule.Bilinear`
  (21), `Algebra.Operations` (117), `Group.TypeTags.Basic` (64), `Group.End`
  (138), `Group.Conj` (62), `Group.Subgroup.Map` (172), `Group.Subgroup.Ker`
  (200), `Group.Submonoid.Membership` (100), `Ring.Prod` (33), `Star.Basic`
  (93), `Order.Module.Defs` (178), `Polynomial.Coeff` (59),
  `Polynomial.Eval.Coeff` (31), `Polynomial.AlgebraMap` (125),
  `Polynomial.Monic` (76), `Polynomial.Div` (93) and `Polynomial.Roots`
  (157); of `Data`, `ZMod.Basic` (189), `Fin.Basic` (80), `Fin.Tuple.Basic`
  (145) and `ENat.Basic` (104). 31211 theorems across 258 modules, 164 of
  the new ones in modules added before.
- Left out, 135: 115 read back with another meaning (see below); 14 at a
  numeral that is a variable; 4 private to Mathlib (`Equiv.Perm.inv_aux`);
  and 2 at an instance the statement itself gives, a proof.

**Done in 0.140.0:**
- A theorem or definition that would read back with another meaning is
  written again with the implicit arguments that differ given by name
  (`lean_backend.md`), and refused only if that does not read back either.
- A numeral that is a variable is Lean's constant, `OfNatOfNat(n)`.
- A proof of `s ⊆ t`, of `S ≤ T` between subobjects, or of a negation applies
  to a proof, as the function it unfolds to (`language_spec.md` §4.1).
- In Lean, a structure's applied field leaves its strict-implicit arguments
  out, and an empty list, and a call Lean would type by a synonym, state
  their types.
- No new module: 31467 theorems across the same 258, 256 more, and 555
  definitions, 16 more. 380 declarations are refused (636), 337 of them
  because they read back with another meaning.

**Done in 0.141.0:**
- The 259th to 288th modules, analysis: of `Topology`, five of
  `UniformSpace` and `Compactness`, six of metric spaces and five of
  topological algebra; of `Analysis`, nine (norms, asymptotics, derivatives,
  convexity, trigonometry, real powers); four of `MeasureTheory`, and
  `SimpleGraph.Basic`. 36368 theorems across 288 modules, 4901 more, and 635
  definitions, 80 more.
- `|x|` where search may miss its lattice or its group is stated at both,
  `abs{l, g}(x)`.
- An instance built on one that a later binder hides is stated.
- `SetRel(α, β)`, Mathlib's abbreviation of `Set(α × β)`, has a set's `∈`,
  `⊆` and the like.
- In Lean, an argument shown at what its type synonym unfolds to is given the
  synonym too, where the synonym is one of its implicit arguments.

**Done in 0.142.0:**
- The 289th to 311th modules: 11 on cardinals and 7 on ordinals of
  `SetTheory`, `Logic.Small` (2) and `LinearAlgebra.Dimension` (3). 38305
  theorems across 311 modules, 1937 more, and 645 definitions, 10 more: 25 in
  the new modules, while 15 of the earlier ones are now externs.
- An extern declares its universe parameters, `extern Small.{w, v}(…)`, and a
  use states them, `Small.{w, v}(α)` (`language_spec.md` §4). They are part of
  the semantic hash; what states none keeps its own.
- The importer states them for a constant whose parameters do not fix them
  all, and where a function is given without the argument that would.
- `verify --offline` compares the levels a source states. The native prover
  leaves what declares them to Lean.
- Two levels are compared exactly, whatever their spelling.

**Done in 0.143.0:**
- The 312th to 345th modules: 12 of `CategoryTheory`, 4 of `MeasureTheory`
  and `Probability`, 2 of `Analysis`, 2 of `Order`, 2 of `Combinatorics`, 3
  of `NumberTheory`, 3 of `FieldTheory`, 3 of `GroupTheory` and 3 of
  `LinearAlgebra`. 41059 theorems across 345 modules, 2754 more, and 738
  definitions, 93 more.
- `∈` at `Order.Ideal`, `Order.PFilter`, `Order.Cofinal`, `Flag` and
  `SimpleGraph.ConnectedComponent`. A `Cofinal`'s is a `Membership` of its
  own, no `SetLike`'s, and the importer knows it by name.
- An extern's check in the generated Lean leaves to Lean the universe levels
  its parameters' constants state, gives every argument where a later
  parameter hides an instance, and gives a hypothesis that starts with an
  implicit binder as `@h`.

**Done in 0.144.0:**
- The 346th to 361st modules, 16 of `CategoryTheory`, and 411 more theorems in
  the 12 of 0.143.0: 42728 theorems across 361 modules, 1669 more, and 852
  definitions, 114 more.
- The checker reads an arrow of a category of functors, cones or comma
  objects, of a product or of an opposite category as the type that category
  defines it to be; a composed, identity or constant functor applied to an
  object; `op (unop X)`; and one structure built twice with other proofs.
- `λ {x: α} ↦ b`, and `projects field N of Ctor` for a field that is a
  function, with its arguments after the structure value.
- A functor, natural transformation, isomorphism or cone written out is
  imported as its constructor applied, so what is defined so unfolds. The
  generated Lean of what mentions one writes every argument.
- A λ's result type may not depend on its variable where one type is expected.
- A local instance at other arguments than those wanted is stated.

**Done in 0.145.0:**
- The 362nd to 397th modules, of analysis, linear algebra, rings and finite
  types, and three of `CategoryTheory`: 46241 theorems across 397 modules, 3513
  more, 86 of them in the earlier modules, and 938 definitions, 86 more.
- Mathlib's abbreviations `EuclideanSpace` and `Subspace` are seen through.
- An equivalence, an adjunction, a limit or a morphism of cones or comma objects
  written out unfolds, and an arrow of an equalizer's shape is read as the type
  it is.
- Lean's own form of a numeral has its value in the checker's arithmetic.
- The generated Lean binds a class that is a hypothesis, and writes a parameter
  that gives an instance under a hypothesis as an implicit one. An import states
  an instance that only an open scope registers.
- The terms of `∑`, `∏` and a set image are of one type, as a λ's result.

**Done in 0.146.0:**
- The 398th to 437th modules, of algebra, analysis and measure theory: 52788
  theorems across 437 modules, 6547 more, 139 of them in the earlier modules,
  and 1120 definitions, 182 more.
- A module's definitions are imported in dependency order, so that each has one
  name, and an extern may unfold to a body that mentions one.
- Mathlib's abbreviations `StrongDual`, `LinearMap.BilinMap` and
  `LinearMap.BilinForm` are seen through.
- `∈` at an `AffineSubspace`.

**Done in 0.147.0:**
- The 438th to 515th modules, of order, algebra, topology and analysis, and 17
  of `CategoryTheory`: 60495 theorems across 515 modules, 7707 more, 167 of them
  in the earlier modules, and 1388 definitions, 268 more.
- A definition whose value leaves an instance to search unfolds.
- The categories of objects over another are the comma categories they are, and
  arrows of monoid objects and of lax monoidal functors are read as their
  morphisms.
- `Nat.succ`, `n + 1 - 1`, `<` at `ℕ`, and a numeral's own form at `Fin`, by
  definition.
- The generated Lean has Mathlib's `maxSynthPendingDepth`, and states a
  function's type at a synonym with an instance, and a level only an instance
  fixes. An import leaves out `meta def`s.

**Done in 0.148.0:**
- The 516th to 644th modules, of concrete categories, homology, algebra, order,
  analysis and topology, 9 of them of `CategoryTheory`: 68964 theorems across
  644 modules, 8469 more, 102 of them in the earlier modules, and 1661
  definitions, 273 more.
- An arrow of a concrete category is read as the homomorphism it is, and an
  object rebuilt from its parts as the object.
- A proof in an unfolding may be `_`, left to Lean.
- Sums at `ℕ` meet once their numerals are added up, and semantic hashes see
  through β-reduction.
- `∈` at 19 more kinds of subsets.
- The generated Lean names the category an arrow's function is taken at. An
  instance of a class by its abbreviation is stated where search misses it.

**Done in 0.149.0:**
- The 645th to 824th modules, of algebra, analysis, topology, order and measure
  theory, 15 of them of `CategoryTheory`: 81145 theorems across 824 modules,
  12181 more, 424 of them in the earlier modules, and 2112 definitions, 451
  more.
- η for functors and pairs, the arrows of an opposite category, and `(F ⋙ G).op`
  as `F.op ⋙ G.op`. The order of `Fin n` is the one of the values.
- An unfolding that does not read back is tried with its implicit arguments
  named and with its proofs left to Lean, after what it mentions is settled. A
  definition only an unfolding mentions is imported with it.
- A module's own irreducible definition is the Lean constant.
- The generated Lean gives an argument that takes an instance first as `@h`, and
  states the type of an inverse at a type synonym, and a level of a function
  that only an instance fixes.
- Terms are shared where a substitution leaves them unchanged.

**Done in 0.150.0:**
- The 825th to 1022nd modules, of arithmetic, analysis, probability, geometry,
  topology, combinatorics and algebra, six of them of `CategoryTheory`: 97907
  theorems across 1022 modules, 16762 more, 412 of them in the earlier modules,
  and 2671 definitions, 559 more.
- Definitions by cases unfold and reduce: `casesOn`, and a `match` as the
  `casesOn` it stands for. Compositions of functors associate, and a natural
  transformation is the one of its components.
- An unfolding whose laws alone do not read back keeps its data.
- The generated Lean states instances that only unfolding a definition finds,
  and the types of results and λs at a type synonym.
- `--nice` runs Lean at a lower CPU priority, on macOS and Linux.

**Done in 0.150.1:**
- `import-lean` and the certificates run in a Lean program that is compiled
  first, and share one copy of `Lean` with the module they read: 0.3 to 0.9 GB,
  not about 2 GB.

**Done in 0.151.0:**
- The 1023rd to 1222nd modules, of analysis, algebra, topology, order, measure
  theory and geometry, 13 of them of `CategoryTheory`: 111281 theorems across
  1222 modules, 13374 more, 431 of them in the earlier modules, and 3060
  definitions, 389 more.
- `∈` on every type of Mathlib v4.36.0 with a membership of its own whose
  elements' type is one of its arguments.
- Definitions of function types are unfolded, and `0`, `1` and `-a` written as
  Lean's constants meet the numeral and the negation.
- Arrows of induced categories and of `Cᴹᵒᵖ`, and tensor products as the
  monoidal structure defines them.
- The generated Lean states a class's implicit argument that search would not
  find, and an instance that is a field of a structure.

**Done in 0.152.0:**
- The 1223rd to 1422nd modules, of topology, measure theory, algebra, analysis,
  geometry and number theory, six of them of `CategoryTheory`: 124520 theorems
  across 1422 modules, 13239 more, 336 of them in the earlier modules, and 3597
  definitions, 537 more.
- `@h`, a variable with none of its arguments filled in, and `@h(a, b)`, its
  arguments by position: values given only hidden arguments have a spelling.
- Modules as objects: the elements of `ModuleCat.of R X`, of a module with its
  scalars restricted, and of a tensor product.
- Sums, products, quotients, powers and opposites of functions at a point.
- The generated Lean gives every argument of a proof whose implicit ones its
  place does not tell.
- A declaration of over a million characters is refused.

**Done in 0.153.0:**
- The 1423rd to 1622nd modules, of topology, algebra, analysis, combinatorics,
  measure theory, order and geometry, ten of them of `CategoryTheory`: 138956
  theorems across 1622 modules, 14436 more, 137 of them in the earlier modules,
  and 4127 definitions, 530 more.
- Representations as objects: the type and the action of `Rep.of ρ`, `X ⊗ Y`,
  `𝟙_`, and the module `forget₂` gives.
- A type defined as a subtype or by a `match` is seen through.
- `∈` on ZFC sets and classes, on box partitions and on boxes.
- The order of a linear order's lattice is that order.
- The laws of an operation are classes, so `Finset.fold` is imported.

**Done in 0.154.0:**
- The 1623rd to 1822nd modules, of analysis, topology, combinatorics, algebra,
  number theory, geometry, measure theory and probability, four of them of
  `CategoryTheory`: 154780 theorems across 1822 modules, 15824 more, 395 of them
  in the earlier modules, and 4786 definitions, 659 more.
- Definitions of category theory and of algebraic geometry unfold wherever their
  value can be written, functors defined elsewhere too: `mapShortComplex`,
  `Over.map`, `Scheme.OpenCover`, `kernel`.
- The diagrams of pullbacks and pushouts, and a fork made of an arrow, are seen
  through; an arrow between arrows of `Cat` is a transformation of them.
- A category's zero arrow has one spelling.
- A theorem reads back whichever of two proofs of one proposition its hidden
  arguments have.

**Done in 0.155.0:**
- The 1823rd to 2022nd modules, of analysis, algebra, combinatorics, topology,
  measure theory, order and logic, 14 of them of `CategoryTheory`: 163949 theorems
  across 2022 modules, 9169 more, 197 of them in the earlier modules, and 5319
  definitions, 533 more.
- A definition of category theory unfolds with the definitions, proofs and
  predicates it is made of, and so does a structure made from another's fields:
  the homology data of an opposite complex, `Spec R`, an open subscheme.
- Two proofs of one proposition are equal where one is a hypothesis.
- An import that starts over keeps what it had settled of everything that does not
  depend on what changed.

**Done in 0.156.0:**
- An import checked again prints, elaborates and compares only what may come out
  otherwise: what each declaration asked of the rest of its module is written
  down, with the answers. The texts are the same, and what is written is still
  checked whole.
- The exporter writes each distinct part of a term once, for less memory.
- The 2023rd to 2122nd modules, of analysis, topology, measure theory,
  combinatorics, algebra, number theory, algebraic geometry, order and
  probability, five of them of `CategoryTheory`: 167368 theorems across 2122
  modules, 3419 more, and 5445 definitions, 126 more.

**Done in 0.157.0:**
- `X ⊗ Y` seen through at its monoidal structure, representations and complexes
  that unfold, restrictions along a composition of maps, arrows of graded objects,
  maps of algebra as the maps they come from, numbers in Lean's own form at ℕ, and
  the words of a formal language: 677 more theorems in the modules imported before.
- A theorem's own heartbeat limit, for the statement Lean takes longest to check.
- The 2123rd to 2222nd modules, of analysis, linear algebra, category theory,
  number theory, measure theory, combinatorics and topology: 171332 theorems across
  2222 modules, 3964 more, and 5610 definitions, 165 more.

**Done in 0.158.0:**
- Open sets and their preimages as what they are made of, arrows in sums and joins
  of categories and between quivers, homology data carried along a functor, the
  tangent space of a vector space, coset spaces as quotients, and partially defined
  linear maps and series in a relation unfolded: 441 more theorems in the modules
  imported before.
- The 2223rd to 2322nd modules, of analysis, algebra, number theory, measure theory,
  order, category theory, combinatorics and topology: 174698 theorems across 2322
  modules, 3366 more, and 5803 definitions, 193 more.

**Done in 0.159.0:**
- `inferInstance` read as the instance it is given, objects that a definition of
  category theory builds (in a center, in an opposite, by a functor composed with
  its inverse), nerves, kernels in the low-degree homology of groups, `∈` of
  Young diagrams and structure groupoids, `≈`, and sums of languages: 460 more
  theorems in the modules imported before.
- The 2323rd to 2422nd modules, of algebra, category theory, topology, analysis,
  probability, number theory and combinatorics: 178129 theorems across 2422
  modules, 3431 more, and 6010 definitions, 207 more.

**Done in 0.160.0:**
- What Mathlib's definitions are where they meet others is a table of 122 equations,
  which a test has Lean check, in place of some of the unifier's functions. With new
  ones on group objects, external products, pseudofunctors, formal coproducts, chosen
  pullbacks, objects with an action and comma categories: 191 more theorems in the
  modules imported before.
- Imports of category theory are faster than with 0.159.0: terms tell whether they
  hold a universe level or a redex, and compute their hash only when it is asked.
- The 2423rd to 2522nd modules, of algebra, analysis, category theory, order, number
  theory, probability and topology: 180858 theorems across 2522 modules, 2729 more,
  and 6163 definitions, 153 more.

**Done in 0.161.0:**
- `import-lean` takes many modules, `-j` at a time, in one run. ProofLang's Lean
  programs are kept compiled, in the user's folder for caches, and Lake is asked for a
  workspace's `LEAN_PATH` once in a run.
- 19 more equations (141), in place of three of the unifier's functions and of parts of
  two more: homology data carried along a functor, functors out of a sum or a join of
  categories, and the points of an open set. Four more theorems (`Join.Basic`):
  180862 across 2522 modules.

**Done in 0.162.0:**
- `import-lean` of many modules exports 32 of them from one Lean process, which loads
  what they import once; each reads as from a process of its own.
- Every refusal of the 402 modules with three or more was traced to its cause, and the
  commonest read: an instance an `∃` binds, arithmetic at a stated instance, one
  instance by two ways up its class's parents, an arrow between propositions a
  definition hides, a numeral in Lean's own form, casts into more types, what
  `Quaternion` is, the whole open set, `Cat`'s identity, restricted maps of monoids
  and the objects of chosen pullbacks. 344 more theorems in the modules imported
  before, and 357 fewer refusals.
- The generated Lean tells a constant of Mathlib from the module's own where the
  module's name ends as the constant's begins (`Pi.algebra` in a module `….Pi`), and
  states an argument only a family of proofs mentions.
- The 2523rd to 2622nd modules, of algebra, algebraic geometry, analysis, category
  theory, number theory, probability and topology: 183805 theorems across 2622
  modules, 2943 more, and 6303 definitions, 140 more.

**Remaining:**
- what an equation cannot state is still a function of the unifier, which no test has
  Lean check: one that builds a function (`_moduleKernelReduct`) or a numeral
  (`_simplexAsCategory`), or asks what instance a type declares (`_tensorPartReduct`,
  `_selfActionReduct`, `_openSetAsSet`)
- `--nice` does nothing on Windows, which has no `nice` program: its priority
  classes would have to be set another way
- an extern whose body takes an abstracted proof (`._proof_1`) as a whole
  instance stays opaque: the import cannot tell one that search finds
  (`Submodule.module`, by `IsScalarTower.left`) from one it does not
  (`SMulMemClass.toModule'`, by `SMulMemClass.ofIsScalarTower`)
- 816 declarations of the 176 category theory modules are refused, most of them
  as they do not read back with the same meaning. The most are in
  `ComposableArrows.Basic` (77, many of which cite private proofs of the module,
  which have no ProofLang spelling), `Limits.Shapes.Pullback.Categorical
  .CatCospanTransform` (58), `Sites.Hypercover.One` (34),
  `Bicategory.Functor.Pseudofunctor` (24), `Action.Monoidal` (23),
  `LocallyCartesianClosed.ChosenPullbacksAlong` (21),
  `Limits.FormalCoproducts.Basic` (19), `Monoidal.DayConvolution` (17) and
  `Monoidal.Grp` (16: the group structure of `F.obj X`, and that of a tensor
  product, are built in two ways the checker does not compare, as it unfolds no
  instance)
- some statements on the homology and cohomology of a group
  (`GroupHomology.LowDegree`, 15 refused, `GroupCohomology.LowDegree`, 12), on the
  modules over a scheme
  (`AlgebraicGeometry.Modules.Sheaf`, 35) and on pullbacks of schemes
  (`AlgebraicGeometry.Pullbacks`, 32: the index set of a gluing that a definition
  builds is not read as the one it was given) do not read back with the same meaning
- a statement Lean checks only with more than its usual limit of heartbeats is
  listed by name, for its limit to be raised
  (`AlgebraicGeometry.AffineSpace.isoOfIsAffine_inv_appTop_coord`)
- a definition that builds a `Decidable` instance search does not find has no body
  Lean reads, and stays Lean's by name (`FinEnum.ofEquiv`)
- 16 definitions of category theory stay opaque, as Lean does not check that they
  unfold to the value written (`Functor.LeftExtension.isUniversalPrecompEquiv`,
  `Limits.isSplitEpiCoequalizes`, `LocallyRingedSpace.comp`)
- a theorem at an instance of a type variable, used at a definition that unfolds
  to it, or at an instance search does not find at a definition, is refused: Lean
  finds these only with `backward.isDefEq.respectTransparency` off
  (`VectorField.mpullback_mfderivWithin_apply_smul`,
  `ArchimedeanClass.FiniteResidueField.ordConnected_preimage_mk'`)
- the restriction of scalars along a composition or an identity of rings is not
  seen through (`ModuleCat.Presheaf`, 26 refused, `ModuleCat.ChangeOfRings`, 18),
  and some of what `AlgebraicGeometry.Scheme` refuses (9) is at a universe level
  no argument gives
- a warning of Lean's quotes the whole line of ProofLang it is about, which an
  import may make hundreds of kilobytes long: `verify` prints a gigabyte for
  `AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf`, all style warnings
- a value of `forget₂`, a functor from one concrete category to another, is seen
  through only from representations to modules (since 0.153.0)
- an instance stated by an abbreviation of its class is refused where the import
  has no unfolding of the abbreviation (`GradedAlgebra` for `GradedRing`,
  `MvPolynomial.mem_iff_homogeneousComponent_mem`)
- six declarations of `Algebra.DirectSum.Module` do not read back with the same
  meaning: the kernel and the range of a map of direct sums, and the components
  of an internal sum's decomposition (`IsInternal.ofBijective_coeLinearMap_same`)
- a type or a carrier Lean sees through by unfolding a Mathlib definition is
  refused: a subalgebra's elements as those of its
  subsemiring (`Subalgebra.copy_toSubsemiring`), a quotient by an ideal of a
  quotient at another spelling of its ring (`DoubleQuot`)
- a ProofLang definition declares no universe levels (only an extern does), so
  `import-lean` writes one that needs them, as `Cardinal.lift`, as an extern
  that unfolds to its body
- a cast into a quotient ring, a subring, or a ring of linear or continuous maps is
  refused
- a statement Lean reads by unfolding a submodule's `comap` along a composition is
  refused: ProofLang's checker does not unfold it (`Submodule.mapQ_comp`); since
  0.159.0 it reads `↑(g.comp f) x` as `g (f x)`
- an operator at an instance stated since 0.139.0 has no shorter notation:
  the product of two sets is `HMulHMul{instHMul{SetMul}}(s, t)`, and so is
  one search may find after all, as `f + g` of linear maps, whose instance
  takes their ring map (`LinearMap.add_apply`). `≥` and `>` at such an
  instance are still refused, and `verify --offline` accepts a theorem that
  states one only with `--trust-elaboration`
- a cast from ℚ into a field, `(q: K)`, is refused
- a tuple at another spelling of its length (`Fin(n + 1)` where Lean has
  `Fin(NatSucc(n))`) is refused, as `Continuous.finCons` and most of what
  `Fin.Tuple.Basic` still leaves out
- an extern's identity includes the names of its universes: one written by
  hand as `Subgroup(G: Type(u), …)`, where Mathlib has `Type(u_3)`, verifies
  in Lean, and `verify --offline` refuses what uses it (the semantic hashes
  differ)
- `verify --offline` links a type's instance beside a class it does not know
  (`Subgroup(G)` beside `Compl(G)`) only when the source states it,
  `Subgroup(G){i}`
- `verify --offline` accepts a limit at ℚ or ℂ only with
  `--trust-elaboration`: their topologies come from a norm, which the
  library pins do not hold. Pinning them means regenerating the pins over a
  larger part of Mathlib
- `\` at a set, a `Finset` or a function type where a local binder may
  provide it, or at a member of a local family (`x i`) beside another
  family, is still refused; none in the suite
- an imported definition's or unfolding's arithmetic drops the definition's
  own instance (`MulLECancellable`'s `a * b`, at its `[Mul α]`), as `*`, `+`
  and the like state theirs only where search may miss it: the definition
  at two multiplications of one type unfolds alike, and ProofLang's checker
  takes the two for equal; Lean's check rejects it. In a definition, `≤`, `<`,
  `max` and `min` state theirs since 0.129.0, `\` since 0.126.0 (in an
  unfolding too). An extern's unfolding still drops an order (`OrderIso`'s
  `x ≤ x'`, at its `LE(α)`): stated there, measured in 0.129.0, 16 theorems
  of `Order.Hom.Basic` and `Order.Hom.Set` no longer import, as the checker
  does not read `le{SubtypeInstLE}(a, b)` as `a ≤ b`, nor a stated `≤` at a
  set as `⊆`. So does a definition written in ProofLang with a plain `≤`
  where it has an order parameter
- an order relation at a synonym of its first operand's type whose first
  operand's type its head does not show (a polymorphic constant's result)
  is refused by the self-check since 0.125.0, where stating its instance
  would import it (0.124.0 does for a variable's or a constant's type);
  none in the suite. So is one at a synonym whose order is its unfolding's
  (`Additive α`), which Lean would accept. Two order types that differ
  only in a constructor's argument (`List(WithTop(α))`), whose form the
  check cannot tell (a `match`, a projection), or re-read at a number type
  are still left to Lean's check
- 0.116.0's sole-instance rule, and 0.117.0's inner-type check, do not
  see an explicit `(c : C α)` of a class no extern has named as one (an
  instance binder `[c : C α]` counts, whatever `C`); an extern class's
  hierarchy is not known, so a data class beside an order one counts as
  a competitor unless listed (`Unique`, `Inhabited`). The inner-type check
  compares the used binder's class, not the class searched at that type:
  `[DecidableEq α]` beside a used `[LinearOrder α]` makes `≤` stated
  though `LE α` is searched; an instance family whose type mentions none
  of its indices (`∀ m : ℕ, Preorder α`, whose `m` search cannot fill)
  counts too. Both only state more. Two binders the instance uses both
  compete only as one class or two prelude classes of one family: a
  class and a mixin over it (`[Lattice α] [BoundedOrder α]`, whose IR
  type drops the `LE α` it takes) must not, and two extern classes, one
  extending the other, are not told apart from those. An extern's own
  instance argument
  still compares no family (`_externInstanceMissed`: the stated
  `le{(FooInstLE)}` leaves its `LE α` to search)
- a module's own definition that no own instance is keyed on is still a
  ProofLang copy: another module's instance, or a later one, keyed at it
  would not be found at the copy (none in the suite)
- `Logic.Equiv.Fin.Basic`'s 4, `Fin 2`'s self-check mismatches:
  `prodEquivPiFinTwo_apply` and `_symm_apply` need, measured in 0.108.0
  (not released): `Fin.cons` reduced at a numeral (a checker rule, `x` at
  `0`, `p(v - 1)` at `v`), `Matrix.vecCons` transparent (its Lean value
  has fewer λs than the extern has parameters, its result η-expanded:
  the unfolding applied to the rest), `Nat.succ(n)` against `?m + 1`,
  and the unfolding's self-check reading `Nat.succ(t)` as `t + 1` (the
  printed form's `Fin.cons` motive is at `Fin(n + 1)`). Even then
  `Matrix.vecEmpty` and `finZeroElim` must both unfold to `Fin.elim0`,
  which the import does not otherwise have (an unfolding adds no
  definition) and whose own value is an empty `match` (refused as
  compilation machinery). And `Fin.preimage_apply_01_prod`: an inner
  `Fin.cons` motive's binder is at `Fin(0 + 1)` (the callee's `Fin(n +
  1)` instantiated) where Lean's is at `Fin 1` (its primed form imports
  since 0.110.0).
  `prodEquivPiFinTwo` itself now meets its self-check alone, but stays an
  extern in the bulk import
- the primed composition lemmas of `Order.Hom.Lattice`
  (`LatticeHom.coe_comp_inf_hom'`): `map_inf (f.comp g)`, given as an
  `InfHom.mk`'s proof field, has `⇑(f.comp g)` where the field expects
  `⇑f ∘ ⇑g`. Lean accepts it by unfolding four definitions in a chain:
  `LatticeHom.comp` (a `let`/`have` body with auxiliary proofs),
  `SupHom.comp`, and the `FunLike` instances of `LatticeHom` and `SupHom`
  down to `toFun`. The checker would need each transparent; measured in
  0.107.0, set aside for two theorems
- an operator left to search at a type synonym other than `OrderDual`
  (the checker unfolds a synonym where it compares types, and only
  `OrderDual`'s order and lattice operators are told apart, since 0.103.0
  and 0.115.0). The 0.115.0 check is conservative: a call whose result is
  never written out (`have p := h(a, b)`, Lean inferring `p`'s type), or
  that Lean accepts by unfolding (`a ≤ a` at either type), is refused too
- the bodies of the definitions above as checked definitions: an
  operator unfolded through its instance where no form states it (`≤` on
  a subtype, `Subtype.le`, whose instance the checker would have to
  find), instance
  search at a local family (`Function.update`'s `DecidableEq(α)`)
- an equivalence written out whose proofs do not read back
  (`Equiv.trans`: `e.toFun` against `⇑e`, which 0.103.0's coercion
  reading does not yet bring in; two proofs of one proposition whose
  statements are not propositions by their form, which 0.103.0's
  irrelevance does not read), or whose function is a `match`
  (`Equiv.sigmaSubtype`); a β-redex Lean's term keeps, which the
  semantic hash does not reduce (`sigmaAssocProd_apply_snd_fst`). Nor
  does the hash reduce what 0.100.0's checker does beyond projection
  externs (`p.1` at a pair, an equivalence's coercion): a statement that
  keeps such a redex where its re-elaboration has the reduct is a
  self-check mismatch, refused, not a wrong import
- a `cast` along an auxiliary proof (`Equiv.sigmaSigmaSubtype_apply`,
  `eqRec_eq_cast._proof_1`, read as an eliminator whose motive cannot be
  stated)
- a recursive extern's arms with constructor patterns (only ℕ's reduce),
  and recursive ProofLang definitions unfolded at a constructor as
  recursive externs are
- the refusals left in `Mathlib.Logic.Equiv.Set` (Done in 0.89.0) and
  `Data.Set.Image` (Done in 0.90.0)
- `imax` levels that do not reduce (none refused in the suite, measured
  in 0.114.0)
- fidelity levels 1 and 4

The importer is built in this order:
1. the Lean-side exporter (`ProofLangExport.lean`)
2. the JSON → IR reader
3. fidelity levels 1 → 4
4. the `import-lean` command
5. the round-trip suite (`lean_backend.md` §6)

## Phase 5: proof automation, done in 0.4.0

The order is: lemma index → `rewrite` and `simplify` → `induction` → `search(depth, timeout)` with a Lean oracle. Each step is gated by a benchmark of obligations it must close, so features are not added speculatively.

All four are implemented (`proof_engine.md` §3, Phase 5), together with
structured proofs (`have` claims, `language_spec.md` §6.1). The
`lean`-tagged build tests close a recursive closed form by
`induction(on = n)`, an equation through the lemma index, and the same
closed form by `search`. They also check that `search` fails honestly on a
false goal.

**Done in 0.5.0:**
- **`calc` chains** (`language_spec.md` §6.2).
- **Lemma discovery by shape.** `search` is offered the theorems whose
  conclusion matches the goal's, ranked by the hypotheses the context
  supplies.
- **Search script reuse.** Found scripts are stored by obligation id and
  replayed on later builds.
- **The automation benchmark** (`example/automation/`). Each strategy's
  closed set is pinned in CI: automatic 10/12, induction 8/9, simplify
  8/9, search 7/8.
- **Automated examples.** `EuclidAutomated.prooflang` (32 lines against the
  baseline's 50) and `EulerAutomated.prooflang` (no shorter: the Finset
  steps stay cited), measured in their COMPARISON.md files.

**Done in 0.50.0:** Mathlib's lemmas in `search`: Lean's `exact?` over
the module's imports, its proof stored as an `exact` term, and natively
the Mathlib snapshot's theorems by the shape of their conclusion. The
automation benchmark's search module gained three obligations only
Mathlib's lemmas close (10/11 with Lean, 11/11 natively).

**Next:** Mathlib lemmas for the steps that need `apply` with a function
argument (the Euler example's `Nat.Coprime.prod_left`), which `exact?`
does not unify.

## Phase 6: standard library, started

Done in 0.4.0:
- **Finite sets and big operators** (0.3.0)
- **NumberTheory**: `Prime`, `Coprime`, `ModEq`, `totient`/`φ`, `divisors`,
  `factorial`
- **Analysis**: `Filter`, `atTop`, `nhds`, `Tendsto`, the `Preorder` and
  `TopologicalSpace` classes, and sequence indexing `a[i]`

Done in 0.5.0:
- **Notation**: `a ≡ b (mod n)` and `n!`
- **Combinatorics**: `choose`
- **Functions**: `Injective`, `Surjective`, `Bijective`; `Associative`,
  `Commutative`
- **Topology**: `Continuous`, `ContinuousAt`
- **LinearAlgebra**: `Matrix(m, n, R)`, `transpose`, `det`, with the
  `Fintype` and `DecidableEq` classes

The rest of the plan:

The std library grows from the v0 prelude in dependency order: Logic, Foundations, Numbers,
Sets, Functions → Algebra → LinearAlgebra, NumberTheory, Combinatorics →
Analysis, Topology, Geometry, Probability, Sequences. Each module is a set of
mapping-table entries plus ProofLang-level `law` and `structure` declarations
over Mathlib. Nothing in it duplicates Mathlib.

## Independence from Lean (`doc/independent_verification.md`)

**Stage 1, done in 0.6.0: verification without Lean.**
- `build --certify` exports proof certificates.
- ProofLang's own kernel (`lib/src/kernel/`) re-checks them, down to
  `Init`.
- `verify --offline` links each certified statement back to its ProofLang
  theorem by semantic hash.
- CI verifies the benchmark and both examples on a runner with no Lean
  installed.

**Stage 2, first fragment done in 0.7.0: building without Lean.**
- `build --native` proves the natural-number fragment itself:
  - literal arithmetic and `decide`;
  - linear arithmetic by reflection;
  - `∧`, `∨` and `∃`;
  - induction over the project's (recursive) definitions.
- Its certificate is checked by the same kernel and linking as any other.
- 16/41 of the automation benchmark need no Lean at all.

**0.8.0:** ring identities by reflection, and linear combinations of
hypotheses, so most induction steps close natively. 25/41 of the
automation benchmark need no Lean.

**0.9.0:** the project's inductive types (structural recursion and
induction on them, congruence on constructors), and linear combinations
of hypotheses over polynomials. 29/41 of the automation benchmark need no
Lean, two of them obligations Lean's strategies leave open.

**0.11.0:** Lean's compilations of recursive definitions link to
ProofLang's by a kernel-checked proof, so strict offline verification
covers them (Euclid 12/12, the benchmark 19/23); and linear arithmetic
over ℤ natively. 30/41 of the automation benchmark need no Lean.

**0.12.0:** structures, laws and instance laws link strictly, so every
example project, the 20-module benchmark included (23/23), verifies offline
with no `--trust-elaboration`.

**0.13.0:** instance laws proved natively, divisibility over ℕ (witnesses
by polynomial division or from hypotheses), and substitution of equation
hypotheses. 32/41 of the automation benchmark need no Lean, three of them
obligations Lean's strategies leave open.

**0.14.0:** case analysis on remainders, and `Init` lemmas applied by
matching. 34/41 of the automation benchmark need no Lean: every obligation
over ℕ, ℤ and the project's types, five of them left open by Lean's
strategies.

**0.48.0:** indexed families natively: a `match` on one compiles to its
recursor, and induction on a value or a derivation generalizes its
indices (the families example, 10/10 natively and strictly offline).

**0.49.0:** reflexive types natively (the branching example, 10/10 and
strictly offline), and `induction … with` on parameterized and indexed
types in the native tactics.

**0.53.0:** mutual definitions and theorems in the language (`mutual
definition`, `mutual theorem`, each run one Lean `mutual … end` block),
compiled natively to the block recursor, and mutual induction by
`strategy induction` (the forests example: 16/16 with Lean and strictly
offline, the automated module 8/8 natively).

**0.54.0:** indexed families' remaining gaps natively: a written-out
vector (numerals in unification and defaulting), a `match` at an index of
its own (the index equation through the cases, linked offline by proof),
and `cases` at a numeral index in the native tactics (the families
example: 15/15 with Lean, natively and strictly offline).

**0.55.0:** the native tactics run `match x with | .c names => …` on a
project type, and a mutual group of `by:` blocks by the block recursor,
a call of the group's theorem on a field being that field's hypothesis
(the forests example: 16/16 natively).

**0.56.0:** nested types natively: mutual definitions, mutual induction,
mutual `by:` blocks and `cases` over the recursor's motives' domains (a
nested occurrence's `Seq(Rose)` included), linked offline by proof (the
roses example: 10/10 with Lean, natively and strictly offline).

**0.59.0:** ProofLang's `List` has constructors, `nil` and `cons` (Lean's
`List.nil` and `List.cons`), for `match`, terms and nesting through it;
nested types with parameters (`Rose(α)` inside `List(Rose(α))`), their
mutual groups at an instance (`Rose(ℕ)`) natively and linked offline by
proof (the lists example: 11/11 with Lean, natively and strictly
offline).

**0.62.0:** a `match` that does not recurse on a mutual or nested type
(its recursor, the other motives `PUnit`), and mutual definitions generic
in the nested type's parameters (`count(α: Type, r: Rose(α))`), natively
and linked offline (the lists example: 15/15 with Lean, natively and
strictly offline).

**0.66.0:** mutual theorems generic in the parameters (`mutual theorem
count_copy(α: Type, r: Rose(α))`), proved by `by:` blocks: natively, under
the shared variables, by the block recursor at `Rose α` (the lists
example: 17/17 with Lean, natively and strictly offline).

**0.68.0:** `strategy induction` on such a group: each case's hypotheses
are the siblings at the shared variables and a field (`have ih₁ :=
counts_copies α ks` in Lean), and without Lean each case is proved by the
portfolio under the shared variables (the lists example: 19/19 with Lean,
natively and strictly offline).

## Phase 7: AI integration (Later)

**Done in 0.51.0:** `prooflang obligations` (the obligations not yet
verified, as JSON with their goals, spans, ids and last verdicts) and
`prooflang submit` (a candidate checked in a copy of the project, with
Lean or natively; `--apply` writes a verified one into the source).

**Done in 0.58.0:** `prooflang find` (the theorems whose statement
contains a pattern with `_` holes, in the project or, with `--lean`, a
Mathlib module; each with its id, verdict and how to cite it).

This phase adds:
- an obligation JSON API and the `submit` command (done in 0.51.0)
- an MCP server exposing `check`, `inspect`, `obligations`, `submit` and `verify`.
  It follows the structure of ApolloVM's `lib/src/mcp/`, built on `dart_mcp`
- `search` (semantic search over the theorem index): done in 0.58.0 as
  `prooflang find`, a pattern with holes matched against the elaborated
  statements of the project or of a Lean module (`--lean`)
- incremental verification for agents: done in 0.67.0 as `verify
  --incremental` (a theorem verified before, with nothing it depends on
  changed, is an axiom of its statement and keeps its record); since
  0.70.0 mutual groups too (reused whole)
