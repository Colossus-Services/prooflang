# Lean 4 backend and interoperability

Deliverables 6 (Lean backend integration) and 7 (importer and exporter strategy).

## 1. Toolchain (inspected on 2026-11-28)

| Tool | Version | Source |
|---|---|---|
| elan | 4.4.0 | Homebrew (`/opt/homebrew/bin/elan`) |
| Lean | 4.36.0 (`leanprover/lean4:v4.36.0`, the elan default `stable`) | elan |
| Lake | 5.0.0-src+611c117 | bundled with Lean 4.36.0 |
| Mathlib | tag `v4.36.0` | `github.com/leanprover-community/mathlib4` |

Mathlib `master` currently pins `v4.37.0-rc1`. ProofLang pins **Mathlib's
release tag that matches the installed stable Lean**, here `v4.36.0`. This
needs no extra toolchain download and keeps builds reproducible.

The pin lives in one place, `lib/src/lean/toolchain.dart` (Phase 3). That file
is the source for the generated `lean-toolchain` and the `rev` in `lakefile.toml`.
Changing the pin is a deliberate, changelogged version bump.

Probe result: see §8.

## 2. Code generation

### 2.1 Mapping

| ProofLang / IR | Lean |
|---|---|
| module `A.B` | `ProofLang/Generated/A/B.lean`, `namespace A.B` |
| `definition f(x ∈ ℝ) → ℝ: e` | `def f (x : ℝ) : ℝ := e` (`noncomputable` when needed; Lean reports this and we add it) |
| recursive definition | `def` with `match`, structural recursion; `termination_by m` and `decreasing_by tac` when written |
| `Type(u)`, `Sort(max(u, v))` | `Type u`, `Sort (max u v)`, with `universe u v` after `noncomputable section` |
| `inductive V(α: Type) → ℕ → Type:` | `inductive V (α : Type) : ℕ → Type where`, constructors with their result types |
| consecutive `mutual inductive` | one `mutual … end` block |
| a run of `mutual definition`s, or of `mutual theorem`s (since 0.53.0) | one `mutual … end` block each |
| `strategy induction(on = t)` on a `mutual theorem` | `match t with`, each arm `have ihᵢ := sibling field` (since 0.68.0 `sibling shared… field`, passing on the variables every member shares before `t`) then the portfolio with the group's definitions unfolded (a structural recursion over the block) |
| `coercion f` (`f : A → B`) | `instance coe_f : Coe A B := ⟨M.f⟩` |
| `extern class C(α) → Type = L` | the type check of any extern; binders of type `C(α)` become `[inst : L α]` |
| `a ≡ b (mod n)`, `n!` | `a ≡ b [MOD n]` (`Nat.ModEq`), `n !` (`Nat.factorial`) |
| `p.1`, `p.2` | `p.1`, `p.2` (`Prod.fst`/`Prod.snd`) |
| `∀ {x: α}: P`, `∀ ⦃x: α⦄: P`, a parameter `(s: Setoid(α))` (since 0.77.0) | `∀ {x : α}, P`, `∀ ⦃x : α⦄, P`, `(s : Setoid α)` (explicit, though a class) |
| `{x: α} → β`, `⦃x: α⦄ → β`; a local of such a type applied, `motive(h)` (since 0.79.0) | `{x : α} → β`, `⦃x : α⦄ → β`; `@motive a b h`, every argument given; an implicit λ `fun {x : α} => …` |
| `f{i}(a, b)`, `le{i}(a, b)`, `max{i}` (since 0.75.0) | `@f _ i a b`, `@LE.le α i a b`, `@Max.max α i`: every argument by position (`language_spec.md` §5.3) |
| an eliminator's motive by name, `EqNdrec{motive := C}(x, h)` (since 0.82.0) | `@Eq.ndrec α a C x b h`: a constant whose parameter `motive` heads its result is written with every argument, as the IR has them |
| `let x := v: e` | `e` with `v` substituted (no Lean `let`) |
| `calc:` | a Lean `calc`, each link `:= by` its own plan |
| `theorem t(a ∈ ℕ): P` | `theorem t (a : ℕ) : P := <proof>` |
| `given: h: P …` | named explicit hypothesis `(h : P)`; anonymous → `(h₁ : P)` |
| `axiom a: P` | `axiom a : P` (and it is reported as a dependency of everything that uses it) |
| `structure S: fields; laws:` | `structure S where` data fields, then each law as a `Prop` field |
| `instance i: S: …` | `def i : S where field := …; law := <proof>` |
| `ℕ ℤ ℚ ℝ ℂ`, `NaturalNumbers` … | `ℕ ℤ ℚ ℝ ℂ` via std mapping table |
| `Set α`, `{x ∈ S \| P}` | `Set α`, `{x ∈ S \| P}` / `{x : α \| P}` |
| `∀ x ∈ S: P` (S a set) | `∀ x ∈ S, P` (Mathlib binder predicate notation) |
| `\|x\|` | `\|x\|` (`abs`) |
| logic nodes | `∀ ∃ ∃! ∧ ∨ ¬ → ↔ = ≠ < ≤ ∈ ⊆ ∣` |
| strategies | see `proof_engine.md` §3 |
| `by:` block | the block verbatim, re-indented under `by` |

The generator follows ApolloVM's contract (`ApolloGenerator`): an IR construct
with no faithful Lean rendering throws `UnsupportedConstructError` naming the
node. It never approximates.

### 2.2 Determinism

Declarations are emitted in source order. Imports are sorted. Generated
hypothesis names are positional. Whitespace is fixed. The header contains the
ProofLang version and the source path relative to the project, and no
timestamp. Golden tests compare the output byte for byte.

## 3. Lake project integration

Two modes:

1. **Standalone (default).** `prooflang build` maintains `generated/lean/`:
   ```
   generated/lean/
   ├── lean-toolchain        -- leanprover/lean4:v4.36.0
   ├── lakefile.toml         -- require mathlib @ v4.36.0; lean_lib ProofLangGenerated
   ├── ProofLangGenerated.lean        -- imports every generated module
   └── ProofLangGenerated/…           -- one file per .prooflang module
   ```
   The first build runs `lake exe cache get`. Later builds run `lake build`.
2. **Embedded.** `prooflang.toml` with `[lean] project = "../my-lean-project"`
   writes into a `lean_lib` of an existing Lake project and does not touch its
   lakefile beyond an optional, documented snippet.

## 4. Source maps and Lean diagnostics

- For every generated file, the generator writes a `<file>.prooflang.map.json`
  sidecar:
  `[{leanStart:{line,col}, leanEnd:{…}, source:{file, startOffset, endOffset}, irNode: <kind>}]`.
- The Lean driver runs `lake env lean --json <file>`. Lean 4 prints one JSON
  message per line, containing `severity`, `pos`, `endPos` and `data`. Each
  message is mapped to the innermost enclosing source-map range. Messages that
  map nowhere attach to the declaration that contains them.
- Mapped messages become `PL5xxx` diagnostics (phase `leanCompile`). The
  original Lean text and position go in `related`.
- Since 0.37.0 each claim of a structured proof (`have`, `obtain`) has an
  entry of its own (kind `claim`, with a `label`: `claim b₁`), covering its
  statement and proof. An error inside it is reported at the claim, and
  named by it: `Lean, at claim b₁: …`. When the error is on an alternative
  of the claim's `strategy automatic` portfolio (Lean's `first` reports the
  last alternative's), it reads `` `strategy automatic` did not close it
  (n alternatives; the last, `field_simp`: …) ``. With `--explain`, the
  diagnostic's hints list each alternative tried, in order.

## 5. Verification records

After `lake build` succeeds, the driver generates a check file containing
`#print axioms <decl>` for every theorem and instance, and runs it. A
declaration is **verified** only if all of these hold:

1. Its module compiles with no `error` messages.
2. It produced no `declaration uses 'sorry'` warning.
3. Its axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`} ∪ {axioms
   *declared in ProofLang* that the user has acknowledged}.

```
VerificationRecord(decl, semanticHash, dependencyHash, toolchain: {lean, mathlib},
                   axioms: List<String>, status: verified|failed|open,
                   leanFile, durationMs)
```

Records go into `.prooflang/verification.json`, which is sorted and
deterministic apart from `durationMs`. Records are the only way a proof
reaches `verified` (`ir_spec.md` §3.2). If the semantic hash, the dependency
hash or the toolchain changes, the record is invalidated.

## 5a. As implemented (Phase 3)

Implemented in `lib/src/lean/` (`proof/` for the planner). Measurements and
Lean's actual behaviour changed parts of the design above, as follows.

**Generated file shape.** Each module produces one `.lean` file containing,
in order:
- the `-- Generated by ProofLang …` header, with no timestamps or absolute paths
- the imports, sorted
- `set_option autoImplicit false`, so an unknown name is an error and never a
  silently introduced variable (brief §17)
- `set_option maxSynthPendingDepth 3` (since 0.147.0), as Mathlib is built: at
  Lean's own depth, instance search gives up on some that Mathlib's statements
  use (the norm of linear maps between spaces of linear maps)
- `set_option` lines turning off the unused-tactic, unreachable-tactic and
  duplicate-namespace linters (see below)
- `set_option linter.internalConstructors false` (since 0.148.0), only where the
  module mentions a constructor Mathlib keeps for itself (`ModuleCat.of` is
  `ModuleCat._mkInternal …`): the linter is about style, and an error by default
- `noncomputable section`, then `namespace <Module>` with the declarations
- the audit block

**How Lean is started** (since 0.150.0 in one place,
`lib/src/process/lean_launcher.dart`):
- `build` and `verify` run one `lean --json -o … -i …` for each module in the
  generated project, with the `LEAN_PATH` that `lake env` gives.
- The programs that read compiled modules, `ProofLangExport.lean` (`import-lean`,
  in the shared Mathlib workspace) and `ProofLangCertify.lean` (certificates), run
  through `lib/src/process/lean_script.dart` (since 0.150.1): the program is
  compiled, and a Lean file that imports it and the modules calls it. What is
  compiled is kept in `prooflang/scripts` in the user's folder for caches (since
  0.161.0), named by the program's text and the version of Lean, and compiled
  anew where Lean cannot read it. The folder may be deleted at any time. A module and the program share `Lean`, which is so loaded
  once: 0.3 to 0.9 GB, where a `lean --run` that loads the modules itself takes
  1.7 GB and more. That one is still used where a module declares a name `Lean`
  has too, since one environment cannot hold both.
- The global option `--nice` starts them through POSIX `nice -n 10`, which the
  processes they start inherit. `nice` replaces itself with the command, so exit
  codes and the time limit work as without it. Only Lean gets the lower
  priority, not ProofLang's own process.
- Where there is no `nice` program (Windows), `--nice` prints a warning and Lean
  runs at the usual priority. It never changes a result, so the build cache does
  not record it.

Specific choices:
- **Instance laws are separate theorems** (`theorem Inst.law : goal := …`),
  which the instance refers to (`law := Inst.law`). This gives one audit
  result per law obligation instead of one per instance.
- **Numerals** are written `(0 : ℝ)` unless they are ℕ, which is Lean's
  default.
- **Operands** of infix operators are parenthesized unless atomic or an
  application. That is deliberately safer than reproducing Lean's
  precedences. An ascribed application before an arrow has parentheses of
  its own (since 0.128.0), `((StrongLT a b : Prop)) → q`: with one pair,
  Lean reads the binders `∀ StrongLT a b : Prop, q`.
- **An arrow from a class binds it** (since 0.145.0): `P.IsMaximal → q` is
  `∀ _ : P.IsMaximal, q`, so that Lean finds the instance `q` needs. A
  parameter that gives an instance only under a hypothesis (`h₀ : a = 0 →
  Nonempty ι`) is written `{h₀ : …}`: Lean's search cannot use it, and refuses
  `[h₀ : …]`.
- **Binder names** are made unique in scope (`x`, `x'`), so nothing can be
  captured. Std constants that are shadowed by a local are qualified with
  `_root_`.
- **Implicit and instance arguments** are omitted, as Lean infers them.
- **The linters that are turned off** are all ones the generated code trips by
  construction:
  - the `first | (intros; tac; done) | …` portfolio is unused and unreachable
    by design
  - a structure named like its module (`Benchmark.Monoid.Monoid`) is a
    consequence of ProofLang's naming

**Imports are targeted (§7), not `import Mathlib`.** Measured on this
machine with a warm cache:
- `import Mathlib` costs about 40 s per Lean run.
- The targeted set (`baseLeanImports` plus each std entry's `leanImports`)
  costs about 1.5 s.
- A module that uses a constant taking a type's topology (`nhds`,
  `Continuous`, an extern's or a definition's `TopologicalSpace(X)`) also
  imports the topology of each number type it mentions (ℕ, ℤ, ℚ, ℝ, ℂ), and
  those of pairs and functions (since 0.131.0): the notions' own modules
  declare no instance.

Two Mathlib v4.36.0 details matter:
- `Mathlib.Logic.Basic` has no `.olean`; `Mathlib.Order.Basic` covers it.
- `Mathlib.Data.Real.Basic` is deprecated in favour of `Mathlib.Basic.Real.Basic`.
  It still resolves, so only Lean's warning reveals it.

The `lean`-tagged std test compiles every entry and fails on any
deprecation. Projects whose `by:` blocks need more lemmas add modules with
`prooflang.toml` `[lean] imports = "Mathlib.X, Mathlib.Y"`.

**Driver: `lean` per module, not `lake build`.** `lake env printenv LEAN_PATH`
is run once per build. Then each module is compiled with
`lean --json -o … -i …`:
- Modules run in dependency order and in parallel (half the cores).
- A module's previous `.olean` is deleted first, so a failed compile can never
  leave a stale one for importers.
- Starting Lake per module would add about 4 s each (measured).
- `lean --json` gives structured messages, where `lake build` output is text.

The generated project is still an ordinary Lake project, and a test checks
that plain `lake build` succeeds on it.

**The audit is inline, at the end of each module**, not in a separate file.
Lean writes no `.olean` for a file with errors, so a separate audit file
would fail wholesale when any one theorem failed. Inline, Lean
error-recovers the failed declaration with `sorryAx` and still reports the
axioms of every other declaration. Observed with Lean 4.36:
- `'A.bad' depends on axioms: [propext, sorryAx]` after a failed tactic
- `[sorryAx]` for an explicit `sorry`
- `[A.myAx]` for a declared axiom

The axiom list is therefore the ground truth. The `hasSorry` warning is
redundant with it and is not reported separately.

**Shared Mathlib.** The project's `packagesDir` points at an existing
workspace's `.lake/packages`. That workspace is chosen by
`lib/src/lean/mathlib_locator.dart`. Explicit settings come first and are
used as given: `--lean-packages`, then `PROOFLANG_LEAN_PACKAGES`, then
`[lean] packages`.

Otherwise the cache folders `<cache>/prooflang/mathlib-<pin>` are tried,
platform-native first:

| Platform | Order |
|---|---|
| macOS | `~/Library/Caches`, `$XDG_CACHE_HOME`, `~/.cache` |
| Linux and other | `$XDG_CACHE_HOME`, `~/.cache` |
| Windows | `%LOCALAPPDATA%` |

A cache folder whose Mathlib is another version is skipped with a printed
note. If none is found, the error lists every folder checked. `export-lean`,
which does not run Lean, falls back to a plain lakefile. The folder name
carries the pin, so a future pin looks for a new folder and older copies
stay usable.

Whichever workspace is chosen, the project copies its
`lake-manifest.json`, after checking that its Mathlib is the pinned
`v4.36.0`, and refuses otherwise. Nothing is cloned or rebuilt.

**Source maps** are written as `<file>.lean.prooflang.map.json`. Lines of a
`by:` block map line-for-line and column-for-column, so a Lean error inside
an author's tactic is reported at the exact token, e.g. `hxy` in
`exact hg (hf hxy)`. Everything else maps to the declaration.

**Incremental builds (task 3.7).** `generated/lean/.prooflang-build.json`
stores Lean's messages per module. Each entry is keyed by a SHA-256 over:
- the toolchain identity, which includes the portfolio
- the module's generated text
- the keys of the modules it imports

A no-op rebuild of the benchmark runs no Lean at all (*0 compiled, 20 cached*)
and finishes in about 3 s, including `dart run` startup. Timeouts are never
cached.

**Incremental verification (since 0.67.0).** With `verify --incremental`
(or `build --incremental`), Lean does not prove a theorem again when an
earlier `--incremental` build verified it and its *key* is unchanged.
- **The key** is a SHA-256 over three things:
  - the module's *base key*: the toolchain identity, the module's generated
    Lean with a placeholder where each theorem is and without the audit,
    every theorem's semantic hash in declaration order (its statement), and
    the base keys of the modules it imports;
  - the theorem's own generated lines (its statement and proof);
  - the keys of the earlier theorems those lines name (theorems it may
    cite, whose proofs are part of its verdict). This over-approximates:
    a local variable named like a theorem counts too.

  So editing one proof re-proves that theorem and those citing it. Editing
  a statement, a definition or anything else in a module, or moving a
  theorem, re-proves every theorem in it, and in the modules downstream.
- **Whole module:** a reused record stands only if Lean ran the whole
  module. The stubbed module ends with `#eval` of a marker, which must be
  reported, and there must be no error outside a declaration.
- **Generation:** such a theorem is written as an `axiom` of its
  statement, which later declarations cite as before. It has no audit, and
  its record is the earlier one, marked `reused` (*earlier build* in the
  text report).
- **Axioms:** a theorem citing it finds the stub among its `#print axioms`
  and is checked against the axioms the stub was verified with instead. A
  stub never hides `sorryAx` or an undeclared axiom.
- **Mutual groups** (since 0.70.0) are reused whole or not at all. A
  group's key covers every member's lines, so editing one member re-proves
  the group. A reused group's members are axioms outside any `mutual`
  block, which takes none.
- **Search:** a `strategy search` theorem is proved once more after its
  search first verifies it, because the next generation replays the found
  script. That replay is text Lean has not compiled (a script may not
  even parse back), and a verdict is kept only at the key of text Lean
  compiled. From then on it is reused like any other theorem.
- **What is never reused:**
  - a theorem that failed or is open;
  - any theorem of a module that did not compile at all, or whose import
    failed.
- **Storage:** the cache is `generated/lean/.prooflang-incremental.json`,
  keyed by Lean name.
- **Certificates:** `--certify` ignores `--incremental`, because a
  certificate needs every proof.

The default `verify` stays a full build.

**Known noise.** Lake (not Lean) warns that Mathlib "is designed for use with
the module system; consider adding `module`". Opting generated files into the
Lean module system would change declaration visibility, and it is not needed
for verification. It is deferred.

## 6. Lean → ProofLang import (Phase 4)

### 6.1 Parsing strategy

We do not write a Lean parser in Dart. Lean's syntax is extensible: Mathlib
defines new notation constantly, so a Dart parser would always be incomplete.
Instead:

- A small **Lean-side exporter** (`lib/src/importer/ProofLangExport.lean`; how it
  is run: "How Lean is started" above) walks the elaborated `Environment` and writes
  declarations as JSON. It covers names, universe parameters, types and values as
  `Expr` trees, binder info, structure info, and source ranges from the
  declaration ranges extension. A term is written as the list of its distinct
  parts (since 0.156.0), each naming its own by their places in it: written out
  wherever they occur, those of `AlgebraicGeometry.Modules.Sheaf` took gigabytes.
- The Dart importer reads that JSON into IR. `Expr` maps almost 1-to-1 onto
  Expression IR. Known Mathlib constants (`HAdd.hAdd`, `Membership.mem`, …)
  map back onto logic and operator nodes through the std table, read in reverse.

### 6.1a As implemented

`prooflang import-lean <Module> (--decl <name>... | --all) [-o file] [--module Name]`.
`--all` imports every theorem and definition the module itself declares.
Since 0.161.0 `prooflang import-lean <Module>... --all --output-dir <folder>
[-j <count>]` imports many, `-j` at a time: `Mathlib.A.B` is written to
`<folder>/Imported/Mathlib/A/B.prooflang`, and one that fails is reported and stops
no other. Since 0.162.0 Lean exports 32 of them from one process, which loads what
they import once, one such process at a time and one group ahead of the modules being
checked. It takes 3 GB or more. What it says of a module does not depend on the
others: all 2522 modules read as from a process each. Where a group fails (two of its
modules declare one name, or one is missing), each of its modules that was not
exported has a process of its own, as alone.
The exporter skips generated declarations (equation lemmas, `match_`
auxiliaries, functional-induction principles, instances, notation; since
0.73.0 `noConfusion`, `ctorIdx` and derived congruence lemmas, since 0.76.0
the derived eliminators `casesOn`, `recOn`, `below`, `brecOn`).

Since 0.4.0:
- Definitions are exported with their bodies (`--values`).
- A Lean constant the standard library provides maps to it (`Nat.Prime` →
  `Prime`).
- A theorem that mentions an imported definition refers to the ProofLang
  definition.

The steps:

1. **Export.** It runs the exporter in the Mathlib workspace, which is found
   the same way `build` finds it. The exporter's JSON (format version 1)
   carries each declaration's type as an `Expr` tree, binder information, the
   defining module and source range, plus the same for every constant used.
2. **Convert** (`LeanToIr`). Each Lean binder becomes one IR binder, so de
   Bruijn indices carry over. The one exception is a non-dependent `P → Q`,
   which becomes an implication and is shifted.
   - Recognised and mapped to ProofLang operators, with type and instance
     arguments dropped: `And Or Not Iff True False Eq Ne LE.le LT.lt GE.ge
     GT.gt Dvd.dvd`, the `H*` arithmetic classes, `Neg.neg`, the set
     operations, `Membership.mem` (collection first in Lean 4), `OfNat.ofNat`,
     `Exists`, `ExistsUnique`, `Function.comp` and `Set`. The number types map
     to the std ones.
   - Every other constant becomes an `extern` with its Lean type. Implicit
     parameters stay implicit (`{α: Type}`), and instance parameters stay
     instance parameters. The class of an instance parameter that the
     prelude does not provide becomes an `extern class` (since 0.5.0).
     The exporter closes over the constants' own types, so a class such as
     `Max`, mentioned only in `Max.max`'s type, is exported too.
   - **Instance projections** (since 0.72.0). A class projection at a
     reducible instance built from a local instance binder becomes that
     binder's projection when Lean's `whnf` makes it one on the same
     carriers: `⇑f` at `EquivLike.toFunLike x` is `EquivLikeCoe(f)`.
     ProofLang's checker searches no instances, so it could not see the
     two as one. The exporter marks instance-reducible definitions
     (`"instanceReducible": true`). Not unfolded: an instance built from
     the arguments, one across a type synonym in any class argument
     (`OrderDual`), a concrete one (`⇑e` of an `Equiv` stays the coercion,
     as Mathlib states it). Each definition unfolded is instantiated at the
     use's universe levels.
   - **Recursive unfoldings** (since 0.88.0). The exporter sends a
     structurally recursive definition's equation lemmas (`Nat.iterate.eq_1`,
     `eq_2`, generated in `MetaM`) as `match` arms: the *discriminants* are
     the parameters some equation does not take as a plain variable, and
     each arm's patterns and body come closed over the parameters and the
     arm's own variables (`"equations"`). Its extern then unfolds to that
     `match` (`language_spec.md` §4, recursive externs); its compiled
     `brecOn` value would not convert.
   - **Stated instances** (since 0.75.0; refused before). An instance
     argument is a hole, left to Lean's search, unless search may find
     another: one built from the arguments (`Subtype.semilatticeSup
     Psup`), one of two binders in scope that may provide it (`LE.ext`'s
     `x` and `y`), or a classical one (outside `open Classical`). That one
     is stated, `f{i}` (`language_spec.md` §5.3), with every instance
     argument before it: an extern's or a definition's by its parameter,
     `≤`, `<`, `max` and `min` as `le{i}(a, b)`, `lt`, `max`, `min`, and
     (since 0.126.0) `\` at a local `[i : SDiff α]` as the extern's
     `SDiffSdiff{i}(a, b)`. In a definition's body, an operator that has
     such a form always states a local instance (`\` since 0.126.0, in an
     unfolding too; `≤`, `<`, `max` and `min` since 0.129.0):
     `IsTop({α}, x: LE(α), a: α)` is `∀ b: α: le{x}(b, a)`, and `a ≥ b`,
     which has no form of its own, is `le{x}(b, a)`. The plain operator
     drops `x`, so the definition at two orders of one type would unfold to
     one term. An instance that is not registered as one
     (`IsSimpleOrder.linearOrder`; the exporter marks it
     `"unregisteredInstance": true`) is stated too since 0.129.0, as search
     does not find it. Still refused: the other operators', which have no
     form at an instance. A local instance of the same class at other
     arguments than those wanted is stated too since 0.144.0
     (`colimit.post_post`'s `h : HasColimit ((F ⋙ G) ⋙ H)` where `HasColimit
     (F ⋙ (G ⋙ H))` is): search does not unfold `⋙` to see the two equal.
     Since 0.145.0 so are a class's own projection that is an instance only
     where a scope is open (`RCLike.toPartialOrder`, of `ComplexOrder`), and
     `decidableEq_of_subsingleton`, which search tries after the
     `Classical.propDecidable` that the generated Lean opens. Since 0.148.0 an
     instance of a class by its abbreviation is marked too
     (`MvPolynomial.gradedAlgebra : GradedAlgebra 𝒜`, which is `GradedRing 𝒜`,
     an instance only in the file that defines it).
   - **One name per definition** (since 0.146.0). A module's definitions are
     imported in dependency order, each after those its type and body mention.
     Before, one mentioned ahead of its turn became an extern too, and what
     used both names did not read back (`limit(G)` and
     `CategoryTheoryLimitsLimit(G)`). An extern may now unfold to a body that
     mentions an imported definition.
   - **Abbreviations of types** (since 0.146.0). The exporter sends the body of
     an `abbrev` of a type up to a larger size, and an instance left to search
     in it need not be imported otherwise, so `StrongDual`,
     `LinearMap.BilinMap` and `LinearMap.BilinForm` unfold to the linear maps
     they are. An instance that is as a whole a proof Lean abstracted
     (`._proof_1`) still keeps an extern opaque: search may not find it
     (`SMulMemClass.toModule'`, whose `haveI` is by a lemma that is no
     instance).
   - **Category theory's structures** (since 0.144.0). A functor, a natural
     transformation, an isomorphism, a cone or an object of a comma category
     written out in a definition's body (`Functor.mk …`) is imported as its
     constructor applied, so `Functor.op` is an extern that unfolds to it.
     The generated Lean of a declaration that mentions such a constructor,
     or a proof Mathlib gave one, writes every argument (`@NatTrans.mk C _ D
     _ F G …`): Lean's elaborator would otherwise have to find the category
     and the objects before it knows the arrow's type. Since 0.145.0 also an
     equivalence, an adjunction, a limit or colimit (`IsLimit.mk`,
     `LimitCone.mk`), and a morphism of cones, cocones or comma objects; since
     0.147.0 also a monoid object, and a morphism of these or of lax monoidal
     functors. Every argument is written too, since 0.147.0, in a definition
     that is a construction of category theory (`Comma.map α β`, whose functors
     Mathlib names) and in the check of a proof Lean abstracted.
   - **Proofs in an unfolding** (since 0.148.0). Where a proof Lean abstracted
     (`Over.post._proof_5`) does not read back, `_` takes its place in what
     unfolds to it. Before, the whole unfolding was dropped, and what needed it
     refused. Such an unfolding is checked as `(rfl : … = …)`: Lean fills no
     hole of a statement it is to prove, but does those of an ascription. Since
     0.149.0 `_` is also tried where the proof does read back but the unfolding
     that cites it does not (`Functor.mapMon`, given a `∀` where a Π is
     expected), after naming the unfolding's implicit arguments. Since 0.150.0,
     where that does not help, only the laws of the structure written out become
     `_`, and a proof inside its data stays (`Sieve.functor`).
   - **What an unfolding needs** (since 0.149.0). An extern of category theory
     may unfold to a definition no declaration mentions, which is then imported
     too, when that definition gives a structure: `coyoneda` is `yoneda.flip`,
     so `Functor.flip` comes with it. The exporter sends the bodies of category
     theory's definitions up to a larger size (30000 characters of JSON, and
     300000 for a structure written out). A definition that does not read back
     is settled before an extern loses its unfolding for mentioning it.
   - **Irreducible definitions** (since 0.149.0) of the module itself are
     imported as externs. Lean does not unfold the constant
     (`Algebra.TensorProduct.mul`), so a theorem about a copy of it is not one
     about the constant, and Lean rejected the proof that cites Mathlib's.
   - **An argument that takes an instance first** (since 0.149.0) is written
     `@h`, and a λ `@(fun (x : DecidableEq ι) => …)` (without the `@` where the
     λ is itself applied, which Lean does not take). A law such as
     `MultilinearMap.mk`'s is `∀ [DecidableEq ι], …`, and Lean reads a bare `h`
     there as `h` at an instance it searches for.
   - **An inverse at a type synonym** (since 0.149.0) states its type where
     every argument is written: `(Inv.inv z : Circle)`, which Lean otherwise
     reads at the subtype that `Circle` unfolds to.
   - **Concrete categories** (since 0.148.0). `ConcreteCategory.hom` and the
     like are written with every argument but those that searching for a later
     instance gives (`@ConcreteCategory.hom GrpCat _ (fun X Y => …) _ _ _ X Y
     f`), as Lean cannot find the category from the arrow's type. A universe
     that is the applied constant's own is `_` in a stated type (`show Cᵒᵖ ⥤
     Type _ from X`). The check of an unfolding about category theory is
     elaborated with `backward.isDefEq.respectTransparency false`, as Mathlib
     compiles many of those definitions: a module `(restrictScalars f).obj M`
     has the instances of `M` only once the functor is unfolded. The kernel
     checks the result all the same.
   - **An abbreviation of a class** (since 0.148.0) at the module's own
     definitions (`HomologicalComplex.HasHomology K i`, which is
     `((shortComplexFunctor C c i).obj K).HasHomology`) keeps those as the Lean
     constants they are, externs that unfold: a local instance of it is none at
     a copy of the functor.
   - **Definitions by cases** (since 0.150.0) of category theory unfold.
     `parallelPairObj` is a `match`, which Lean compiles to a constant of its
     own (`f.match_1`) over the type's `casesOn`: that constant is written out,
     so the unfolding is a `casesOn`, which the checker reduces
     (`type_system.md` §4). One whose cases carry equations stays a constant.
     The generated Lean of a module that has either sets `smartUnfolding
     false`, as Lean otherwise compares no `match` on a variable with the
     `casesOn` it stands for, and states every argument it knows in the cases,
     whose expected type is the motive at a pattern. The kernel checks the
     result all the same.
   - **Instances only unfolding finds** (since 0.150.0) are stated or named, as
     Lean's search unfolds no definition to compare two types: one at a
     definition of the module (`exact Mathlib.t n h`, where `h` is of a type
     that mentions it, and in the check of an extern), a member of a family
     taken at an index of another type, and one at a field of a definition, also
     where a structure literal starts from it (`{ d with … }`).
   - **Types a synonym hides** (since 0.150.0). A result an instance is of, and
     a λ into a type synonym, state their own type where another is expected:
     `(ZeroHom.toFun f : A → Additive M)` at `A → M`, which has no zero there. A
     family given as a composition is written out where an instance is of it
     (`@biproduct.desc J (F.obj ∘ f) …`), as Lean solves it as a λ.
   - **What an import names** (since 0.150.0): also the implicit arguments that
     the first explicit one of an eliminator needs (`EqNdrec{a := a, …}(…)`),
     and the type of a relation between numerals of `ℕ` alone, `(0: ℕ) < 2`.
   - **Definitions of function types** (since 0.151.0). The exporter sends the
     body of one up to the size of an abbreviation's, so the elements of
     `FormalMultilinearSeries` (`∀ n, E [×n]→L[𝕜] F`) are applied: `p(1)`.
   - **Fields that are instances** (since 0.151.0). A field of a structure that
     is no class, `Generators.algebra`, is stated where Mathlib did not register
     it as an instance: Lean's search does not find it.
   - **What the generated Lean states** (since 0.151.0): an implicit argument
     that is a class's, where search has another or none
     (`Monoidal.toLaxMonoidal` at the endofunctors' structure); every argument of
     an equation between a composition and an arrow given as its structure
     (`(f ≫ g).toHom = f.toHom ≫ g.toHom`), whose type names no category; and no
     longer a type's own `Type (max u v)` in the universes of its declaration
     (`DirectLimit F f`), which are not those of its arguments. Since 0.152.0
     also every argument of a proof whose implicit ones its place does not tell
     (`IsOpenImmersion.base_open`, `Continuous.comp_aestronglyMeasurable`), and
     of a structure whose fields' hidden arguments only apply a family to them
     (`GradedRingHom.mk`).
   - **Functions of hidden arguments** (since 0.152.0). A variable `P : ∀ {R S},
     (R →+* S) → Prop` given itself is `@P`, in ProofLang and in Lean, and
     `@P(R, S)` where only hidden arguments are given (`doc/language_spec.md`
     §5.4). It was refused. A hypothesis that takes an instance after hidden
     arguments (`hPQ : ∀ {R S} [CommRing R] …`) is `@hPQ` in Lean, also in the
     proof that cites the Lean theorem.
   - **Sums of functions at a point** (since 0.152.0): `(f + g)(x)`, and the same
     for `-`, `*`, `/`, `^`, a negation and a numeral. It was refused.
   - **Constructors that do not read back** (since 0.152.0) are left out before
     the projections of their structure, which mismatch only for naming them.
   - **At most a million characters** a declaration (since 0.152.0). A few, with
     every implicit argument named, take more (`PreOneHypercover.isoMk_aux`),
     which Lean does not check within its time limit: they are refused, and a
     proof as long is left to Lean in what cites it.
   - **Types defined as another type** (since 0.153.0). A `def` whose value is a
     subtype is exported with its unfolding, as one whose value is a function
     type is, and so is a type given by a `match`. `Std.Commutative` and
     `Std.Associative`, the laws of an operation, are classes, so `Finset.fold`
     takes them as instances.
   - **Instances search does not find** (since 0.153.0). Of two binders of a class
     that itself takes an instance (`DayConvolution F G`), the one meant is
     stated. An instance of a type variable, used at a definition that unfolds to
     it (a field `𝕜` as its own tangent space), is found by Lean only where it
     unfolds more than search does: the theorem is refused
     (`VectorField.mpullback_mfderivWithin_apply_smul`). Since 0.154.0 a local
     instance is stated too where an extern takes it at a definition of the
     module (`HasPullback (fst' h f)`): search does not see that the import's
     definition is Mathlib's.
   - **Definitions of category theory** (since 0.154.0), and of algebraic geometry,
     unfold wherever their value can be written: to any of its structures written
     out (`ShortComplex.map` to `ShortComplex.mk`), to the definition they are
     (`kernel f` to `limit (parallelPair f 0)`), which the import then adds, and
     with the proofs Lean set apart from them (`KernelFork.ofι._proof_1`). So do
     functors defined elsewhere (`TopologicalSpace.Opens.map`). Before, only the
     structures the importer lists did. Since 0.155.0 the import also adds what
     such a value is made of: a definition of category theory given as an
     argument (`cokernelIsCokernel f` in `cokernel.desc f k h`), a proof written
     there (`Eq.trans`), the predicate one is of (`IsOpenMap`), and a point of a
     diagram's shape. A structure made from another's fields (`{ s with … }`) is
     one written out, so the points of `Spec R` are the prime ideals of `R`, and
     those of an open subscheme `U` the points in `U`. A raw projection in such a
     value is exported as the projection's function. Since 0.157.0 so do
     representations, the homology of groups and complexes (`Rep.res`,
     `inhomogeneousChains`), and a value that is an abbreviation of a structure
     (`Rep.of ρ`, `ChainComplex.of X d h`) is written out as that structure.
     Since 0.158.0 such a value may also be made of spaces and their open sets,
     equivalences and elements of a subtype (`Opens.toScheme U` restricts a scheme
     along `Opens.inclusion' U`), a partially defined linear map and a series in
     a relation unfold as structures written out, and a projection's function in
     any unfolding stays one (`PreOneHypercover.I₁'` is `Σ i, E.I₁ i.1 i.2`).
   - **Proofs in the end of an arrow** (since 0.158.0). `IsOpenImmersion
     (pullback.fst g f)` has the pullback as a hidden end, with a proof that it
     exists. Read back, that proof is left to search, as the arrow's type leaves
     it; any two are equal, so the self-check compares the two without it. Only
     for a class that is a property of arrows, whose ends neither the text nor
     the generated Lean writes.
   - **`inferInstance`** (since 0.159.0) at an instance it is given is that
     instance. Itself it takes one of any type, which no class names. A
     definition with one in its body is declared by its Lean name, not copied:
     the copy would not unfold.
   - **A relation that may be a type** (since 0.159.0), as `HasEquiv.Equiv : α → α
     → Sort v` (`≈`), is written with its universe levels: only its instance says
     that `v` is `0`, and that `f ≈ g` is a proposition, a hypothesis where a
     theorem assumes it.
   - **Proofs read on their own** (since 0.159.0). `Function.Injective.comp hg hf`
     is generated as `(… :)`, which Lean reads before it compares it with what is
     expected, `Injective ⇑(g.comp f)`.
   - **Maps that only a proof is about** (since 0.159.0). Where an implicit argument
     is a composition of maps or an identity and an explicit one is a proof, every
     argument is stated: `@Foo.lift A A (MonoidHom.id A) h`. The proof's type says
     what the map does, `y ∈ S`, from which Lean does not find the map.
   - **Arrows taken as the structure they are** (since 0.160.0). Mathlib's `@[simps]`
     states `(α ≫ β).f` of `α : FormalCoproduct.Hom X Y`, not of an arrow `X ⟶ Y`. A
     theorem that composes such a variable states every argument, and so which
     category composes it.
   - **Lean's time limit** (since 0.157.0). A `by:` proof that opens with
     `set_option maxHeartbeats N in` sets the limit of the whole theorem, its
     statement too. The importer writes one for the theorems it lists as past
     Lean's usual limit (`AffineSpace.isoOfIsAffine_inv_appTop_coord`), which
     0.156.0 refused.
   - **An import that starts over** (since 0.155.0), with a definition that does
     not read back as an extern, keeps what it had settled of everything that
     does not depend on that definition: which unfoldings are at fault, and which
     declarations need their implicit arguments named.
   - **Proofs Lean set apart** (since 0.154.0). A hidden argument of a theorem's
     statement may read back as another such proof (`f._proof_1` for
     `g._proof_2`) of the same proposition. The two statements are then the same,
     as any two proofs are equal in Lean: the self-check compares them with those
     proofs left out.
   - **Zero arrows** (since 0.154.0). `(0 : X ⟶ Y)` is the numeral wherever one
     instance in scope gives the category its zero arrows; beside another, its
     instance is stated. So it is in the opposite category (since 0.155.0), whose
     zero arrows are that instance's.
   - **Metaprograms** (since 0.147.0). A `meta def` builds Lean's own syntax
     (`Matrix.mkLiteralQ`) and states no mathematics: `--all` leaves it out, as
     it does notation and macros.
   - **Universes** (since 0.5.0). Levels convert to `Type(u)` and
     `Sort(max(u, v))`. Lean infers each universe-polymorphic use, so no
     explicit instantiation is printed. A non-concrete `imax` is
     unsupported (`type_system.md` §5). An extern's own check is written with
     its levels where Lean could not solve for them (`HasEquiv.{u, v} α`),
     but not where one of its parameters states a level (since 0.143.0):
     Lean takes that one from the argument. A proposition whose level only an
     instance fixes states it (since 0.147.0: `WellPowered.{w} C`, by
     `[LocallySmall.{w} C]`), as Lean's search does not solve for one. So does
     a function whose result shows that level (since 0.149.0:
     `FunctorToTypes.shrink.{w} F`, by `[Small.{w} F]`): of two such instances
     Lean takes the last, before it compares the result. A module's own
     definition is imported as an extern where some use of it must
     state a level (since 0.147.0: `Function.Surjective Ordinal.pred`), which a
     ProofLang definition cannot declare.
   - **`let`** (since 0.5.0) converts by substituting its value, which is
     how ProofLang's own `let` elaborates, so the hashes agree.
   - A definition whose body converts becomes a ProofLang `definition`, its
     leading λs (matched with the type's Π) becoming parameters. A body that
     uses Lean's compiled recursion or matching (`brecOn`, `match_`, `rec`,
     `casesOn`, well-founded recursion), or anything unsupported, makes the
     definition an `extern` instead. Externs that the failed attempt had
     created are rolled back.
   - A theorem's leading named binders become its parameters. Its proof is
     `exact @_root_.Original <params>`, and the original's module becomes an
     `import lean` line. The `_root_.` matters: the generated theorem lives
     in the module's namespace and often shares the original's last name
     segment (`cast_inj`), which would otherwise resolve to itself.
   - Names are made unique with a number before any trailing primes
     (`of_comp_iff_2'`), since primes must end an identifier.
3. **Print** (`ImportPrinter`). IR becomes AST, then the canonical printer.
   The rewrites `∀ x ∈ S`, `∀ x > e` and `∃ p ≥ n` are applied only when
   meaning-preserving.
4. **Self-check.** The printed source is parsed and elaborated again. Every
   declaration's semantic hash must equal the converted one.
   - A theorem or definition that reads back otherwise is printed once more
     with its implicit arguments named (since 0.140.0): `DFunLikeCoe{F :=
     MulEquiv(G, G), …}(inv(e), x)`, where `F` would be read as the alias
     `MulAut(G)`. Only the constants whose implicit arguments differ name
     them where that is enough, else every one does. Any other declaration's
     text stays as it was.
   - With `--decl`, a mismatch writes nothing, and the command fails with an
     internal error.
   - With `--all` (since 0.5.0), the declarations that do not re-elaborate
     to their meaning are dropped, along with everything that mentions
     them, transitively. Each is reported, and the rest is checked again.
     One unprintable corner of a module no longer sinks the whole import.
   - An import may be checked dozens of times until nothing is left to settle.
     Since 0.156.0 each check after the first prints, elaborates and compares
     only the declarations that may come out otherwise. What a declaration asks
     of the rest of the module on the way (a name, a type, an unfolding, a hash)
     is written down with the answer, "there is none" included, and its result is
     kept for as long as every answer is the same. What is then written is
     checked once more, whole, from its text alone.

Anything unsupported is reported per declaration, never approximated. That
covers a non-concrete `imax`, Lean names with no ProofLang spelling (such as
`Bool.not`), partially applied connectives, and structure projections. The
round-trip suite (§6.3) measures coverage on whole Mathlib modules.

### 6.2 Fidelity levels

| Level | Output | Guarantee |
|---|---|---|
| 1 Exact preservation | each declaration as `LeanRaw` + its original source text | byte-identical regeneration |
| 2 Structural | IR from `Expr`; ProofLang printed with Lean-like names | elaborates to the same `Expr` (`==` after instantiation) |
| 3 Semantic | std names, binders recognized (`∀ x, x ∈ S → P` → `∀ x ∈ S: P`), given/prove | same semantic hash as level 2 |
| 4 Simplified | structure recognition, law extraction, theorem-parameter folding | Lean `Expr` of the re-export is defeq to the original (checked by Lean) |

A construct that cannot be represented at the requested level falls back to
the highest level that can represent it, ultimately level 1. The fallback is
reported per declaration. Proofs are always preserved as `LeanRaw` tactic or
term text. In Phase 4 the importer never re-proves anything.

### 6.3 Round-trip tests

- `lean → PL(level k) → lean`: the regenerated declaration's type must be
  `Expr`-equal for k ≤ 3. For k = 4 it must be defeq, which Lean checks with
  `example : T_orig = T_new := rfl` for types.
- `PL → lean → PL(level 3)`: the resulting semantic hash must equal the original.

*As implemented* (`test/lean/import_roundtrip*_test.dart`): whole Mathlib
modules are imported with `--all`. The printed ProofLang must pass the
self-check (hash equality with Lean's terms, and since 0.125.0 their order
relations at the same types, reducible synonyms unfolded). Then `verify`
compiles it
back to Lean, where every theorem's proof cites its original, so the kernel
checks that the regenerated statement is the original's. The imported
counts are pinned:

| Module | Theorems | Definitions | Kernel-verified |
|---|---|---|---|
| `Mathlib.Data.Nat.Dist` | 21 (all) | 1 | 21/21 |
| `Mathlib.Data.Nat.Factorial.Basic` | 71 | 2 | 71/71 |
| `Mathlib.Logic.Function.Basic` (universe-polymorphic) | 100 | 4 | 100/100 |

## 7. Mathlib compatibility requirements

- Generated code depends only on `Mathlib` imports listed in the std modules
  that are actually used. The default `import Mathlib` is used only in the
  standalone probe. Phase 3 computes minimal imports from the std table.
- There is no `set_option` that weakens checking. `maxHeartbeats` may be *raised*
  per declaration through a strategy argument. `strategy search` emits
  `set_option maxHeartbeats 0 in prooflang_search …`. Its time is instead
  bounded by its own per-step heartbeat budget and wall-clock limit, and the
  proof it finds is checked by the kernel like any other. Heartbeats bound
  effort, not soundness.
- The std mapping table is versioned with the Mathlib pin. A CI job, tagged
  `lean`, checks each table entry with `#check`.

## 8. Probe

A scratch Lake project (`lakefile.toml` requiring Mathlib `v4.36.0`,
`lean-toolchain` `v4.36.0`) compiles:

```lean
import Mathlib
theorem addition_is_commutative : ∀ a b : ℕ, a + b = b + a := by
  intro a b; exact Nat.add_comm a b
theorem positive_product (a b : ℝ) (ha : a > 0) (hb : b > 0) : a * b > 0 := by
  positivity
#print axioms addition_is_commutative
#print axioms positive_product
```

Result on 2026-11-28:

- `lake update` resolved Mathlib `v4.36.0` to commit
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Its transitive dependencies are
  batteries, aesop, Qq, proofwidgets, plausible, importGraph,
  LeanSearchClient and Cli.
- `lake exe cache get` downloaded 5,802 prebuilt files in about 14 s. The
  project's `.lake` takes **7.8 GB** on disk. This is the R5 cost in `risks.md`:
  generated projects should share one Mathlib checkout, not clone it per
  project.
- `lake build` succeeded, 18,252 jobs in 54 s wall time, all from the cache
  except `Probe`.
- The axiom audit printed exactly what §5 relies on:
  - `'addition_is_commutative' does not depend on any axioms`
  - `'positive_product' depends on axioms: [propext, Classical.choice, Quot.sound]`
- Lean 4.36 warns: *"imports `Mathlib` … which is designed for use with the
  module system; consider adding `module` to the start of this file"*.
  Generated files should therefore start with `module` (Phase 3, task 3.2), so
  that builds stay warning-free. A warning-free build is needed because
  warnings are parsed for the `sorry` check.
