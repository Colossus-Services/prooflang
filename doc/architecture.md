# ProofLang technical architecture

Deliverables 1 (architecture) and 5 (package architecture and dependency graph).

## 1. What ProofLang is, architecturally

ProofLang is a **compiler and mathematical knowledge representation**, not a
syntax skin over Lean:

- It has its own surface language (`language_spec.md`).
- It has its own semantic model and typed IR (`semantic_model.md`, `ir_spec.md`).
- It keeps proofs as a separate graph (`proof_engine.md`).
- Lean 4 + Mathlib is the **first backend** and the **only trusted verifier**
  (`lean_backend.md`).

The Dart side never decides that a theorem is true. It decides what to ask
Lean, and it reports Lean's answer at ProofLang source locations.

## 2. Pipeline

```
 .prooflang source
      │  SourceFile (text, line index)
      ▼
 ┌──────────┐  Token stream with NEWLINE/INDENT/DEDENT, RAW_TACTIC
 │  lexer   │──────────────────────────────────────────────┐
 └──────────┘                                              │
      ▼                                                    │
 ┌──────────┐  Immutable AST, every node spanned           │  Diagnostics
 │  parser  │──────────────────────────────────────────────┤  (code, severity,
 └──────────┘                                              │   phase, span,
      ▼                                                    │   hints)
 ┌──────────────────────┐  Module graph, scopes,           │
 │ semantics/elaborator │  resolved names, inferred types  │
 └──────────────────────┘──────────────────────────────────┤
      ▼                                                    │
 ┌──────────┐  Canonical typed IR + semantic hashes        │
 │    IR    │  + proof obligations                         │
 └──────────┘──────────────────────────────────────────────┤
      ▼                                                    │
 ┌──────────────┐  Proof graph: each obligation gets a     │
 │ proof engine │  candidate (tactic script or reference)  │
 └──────────────┘──────────────────────────────────────────┤
      ▼                                                    │
 ┌──────────────┐  Deterministic .lean files + source map  │
 │ Lean codegen │  + Lake project                          │
 └──────────────┘──────────────────────────────────────────┤
      ▼                                                    │
 ┌────────────────────────┐  lake build, Lean JSON        │
 │ verifier (lake / lean) │  messages, #print axioms      │
 └────────────────────────┘────────────────────────────────┘
      ▼
 Verification records (per declaration): verified | failed | open
```

Each arrow carries an immutable value. A stage never mutates its input, and
every stage returns `(result, List<Diagnostic>)`. A stage runs on partial
input when it can (for example, the parser recovers), but a later stage never
runs on a declaration that an earlier stage marked as erroneous. A broken
definition therefore cannot produce a confusing Lean error.

### Compiler phases (`CompilerPhase`)

The CLI and the JSON output distinguish the phases, as required by brief
§13:

| Phase | Produced by | Meaning of an error |
|---|---|---|
| `parse` | lexer and parser | the text is not ProofLang |
| `semantic` | resolver and module system | unknown name, import cycle, duplicate declaration |
| `type` | type checker | ill-typed term (an early, Dart-side check) |
| `proofGeneration` | proof engine | no candidate proof could be produced (the obligation stays open) |
| `leanCompile` | Lean elaborator, mapped back | Lean rejected the generated code |
| `kernel` | Lean kernel and axiom audit | the proof term was rejected, or the proof uses `sorry` or an undeclared axiom |

## 3. Code layout: one package, layered libraries

The brief proposes 14 packages. We start with **one** `prooflang` package
whose `lib/src/` directories correspond one-to-one to those packages. Every
boundary in the brief exists from day one as a directory with an enforced
import rule. Splitting into separate pub packages later is then mechanical,
and splitting before the interfaces settle would only add version churn.

| `lib/src/` layer | Brief package | Responsibility | May import |
|---|---|---|---|
| `source/` | core | `SourceFile`, `SourceSpan`, `SourceLocation` | — |
| `diagnostics/` | core | `Diagnostic`, codes, `CompilerPhase`, renderers | source |
| `syntax/` | parser | tokens, lexer, layout, Pratt parser | source, diagnostics, ast |
| `ast/` | ast | immutable spanned AST, visitor, printer, dump | source |
| `ir/` | ir, normalizer | IR terms and declarations, substitution, canonical form, semantic hash, JSON, display printer | source |
| `std/` | std | the prelude: names → IR constants → Mathlib names | ir |
| `types/` | types | metavariables, unification, the independent `IrValidator` | ir |
| `semantics/` | semantics, elaborator | project config, module loading, name resolution, elaboration to IR, obligations | source, diagnostics, ast, syntax, ir, std, types |
| `proof/` | proof | proof planning: tactic pass-through, direct resolution, the `automatic` portfolio (search: Phase 5) | ir, diagnostics, source |
| `process/` | — | how `lean` and `lake` are started, at a lower priority with `--nice` (since 0.150.0); how ProofLang's Lean programs read compiled modules (since 0.150.1) | — |
| `lean/` | lean, exporter | Lean codegen, source maps, Lake project writer, `lean` driver, build cache, verification rules and records | ir, std, proof, diagnostics, source, process |
| `importer/` *(Phase 4)* | importer | Lean → IR → ProofLang | source, diagnostics, ast, syntax, ir, std, process |
| `cli/` | cli | the `prooflang` commands | everything |

`types/` deliberately cannot import `semantics/`. The validator re-derives
types independently, so an elaborator bug cannot also fool the check meant to
catch it. `semantics/` imports `syntax/` because the module loader parses the
files it loads.

`test/meta/layering_test.dart` reads every file's `import` lines and fails if a
layer imports something outside its "may import" column. Without that test,
the layering would decay unnoticed.

The public API lives in `lib/prooflang.dart`, which uses sorted `export` lines
(the ApolloVM convention). Code that uses `dart:io`, such as the Lake driver and
the CLI, goes behind `lib/prooflang_io.dart` once it exists. That keeps the core
web-safe, as ApolloVM does.

## 4. Interfaces between phases

```dart
// syntax/
LexResult  lex(SourceFile file);                // tokens + diagnostics
ParseResult parse(SourceFile file);             // AstModule + diagnostics

// semantics/ (Phase 2)
ElaborationResult elaborate(ModuleGraph graph); // IrModule per module + diagnostics

// proof/ (Phase 3)
ProofPlan plan(IrModule module, ProofContext ctx); // obligation → candidate

// lean/ (Phase 3)
LeanEmission emit(IrModule module, ProofPlan plan); // files + source maps
Future<VerificationReport> verify(LeanProject project);
```

Every result type is immutable and carries `List<Diagnostic> diagnostics` and
`bool get hasErrors`.

## 5. Diagnostics

A `Diagnostic` holds:
- `code` (`PL1003`)
- `severity` (error, warning, info)
- `phase`
- `span`
- `message`
- `hints`, a list of actionable suggestions
- `related`, other spans, such as a previous declaration

There are two renderings:

- **Text**, Rust-style with a caret line. This improves on ApolloVM's
  `errorMessageExtended`:
  ```
  error[PL1103]: expected ':' after the theorem name
    --> Main.prooflang:3:14
     |
   3 | theorem foo  a + b = b + a
     |             ^
     = hint: write `theorem foo: …`
  ```
- **JSON**, stable and versioned for AI agents and IDEs:
  `{code, severity, phase, message, file, start:{line,column,offset}, end:{…}, hints}`.

Lean messages arrive with Lean file positions. They are mapped back through
the source map to ProofLang spans and given `PL5xxx` and `PL6xxx` codes. The
original Lean text is kept in `related` so that nothing is lost.

## 6. Incremental compilation

- Every declaration gets a **semantic hash**: SHA-256 of its canonical IR
  (`ir_spec.md` §6). Its **dependency hash** combines its own hash with the
  dependency hashes of everything it references.
- The build cache (`.prooflang/cache/`) maps each dependency hash to its generated
  Lean and its verification record. A declaration whose dependency hash is unchanged
  is not regenerated or re-verified.
- Generated Lean is laid out **one Lean module per ProofLang module**, so Lake's
  own incremental build applies. Finer granularity can come later if needed.

## 7. Determinism

Given the same inputs and toolchain pins, the output is byte-identical: the
generated Lean, the source maps, the IR JSON and the hashes. Concretely:
- There is no hash-map iteration order anywhere in the output. Collections
  that appear in output are ordered by source position or by name.
- There are no timestamps or absolute paths in generated files.
- Generated names are derived from declaration identities, never from counters
  that depend on traversal order.

Golden tests enforce this (`testing.md`).

## 8. Trust boundary

| Trusted | Untrusted |
|---|---|
| Lean kernel; the pinned Lean and Mathlib versions | everything in Dart: parser, elaborator, proof engine, codegen |
| | AI-generated proof candidates |
| | Lean tactic output before kernel acceptance |

Bugs in the Dart compiler can make ProofLang **fail to verify** something
true, or **state the wrong theorem**. They can never make Lean accept a false
proof. The second risk, a theorem translated wrongly, is the serious one. The
mitigations are in `risks.md` (R1): statement round-trips, a readable printed
Lean statement in `prooflang explain`, and golden tests of generated
statements.
