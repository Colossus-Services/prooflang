# ProofLang intermediate representation (IR)

Deliverable 4. Status: specification for Phase 2. Nothing in `lib/src/ir/`
exists yet.

## 1. Role and invariants

The IR is the compiler's central representation. Semantics, the proof engine,
the Lean generator and the importer all speak IR. It must satisfy:

- **I1 (typed):** every term node has a type. The type may be a metavariable
  before checking, but none remain after elaboration succeeds. Raw strings never
  appear as terms. The one exception is `LeanRaw` (§3.8), which is opaque and
  explicitly marked.
- **I2 (immutable):** nodes are deeply immutable. A transformation builds new
  nodes and shares unchanged subtrees.
- **I3 (backend-independent):** no node mentions Lean syntax. The only links to
  Lean are the std mapping table and `LeanRaw`.
- **I4 (canonical-ready):** bound variables are de Bruijn indices with display
  names kept as metadata. Alpha-equivalence is therefore structural equality.
- **I5 (provenance):** every node may carry a `Provenance` (§5). Provenance is
  excluded from equality and from hashing.

## 2. Node families

```
IrModule(name, imports: List<ModuleRef>, decls: List<IrDecl>, meta: ModuleMeta)
```

### 2.1 Type IR

```
Level   := LZero | LSucc(Level) | LMax(Level, Level) | LIMax(Level, Level) | LParam(name)
Sort(Level)                         -- Prop = Sort(LZero)
```

Types are terms (dependent types), so the term constructors below also describe
types. `Pi` and `Sigma` are the type formers.

### 2.2 Expression IR (terms)

```
BVar(index, displayName)            -- de Bruijn
FVar(id, displayName)               -- a local, only during elaboration (locally nameless)
Const(ConstRef, levels)             -- a declared or std constant; levels: those stated, none
                                    -- where Lean infers them (since 0.142.0)
MVar(id)                            -- only during elaboration
Hole                                -- `_`: left for Lean to infer (type_system.md §1)
App(fn, arg)                        -- curried application
Lam(binder, body)
Pi(binder, body)
Sigma(binder, body)
Let(binder, value, body)
NatLit(BigInt) | DecLit(String) | StrLit(String)
Proj(structRef, fieldIndex, term)
Ite(cond, then, else)               -- elaborates to `ite`
Match(scrutinees, arms)             -- arms: (pattern, body); compiled by Lean
Binder(displayName, type, info: explicit|implicit|instance)
```

### 2.3 Logic IR

The logical connectives are *terms*, which is what propositions-as-types
requires. For analysis and printing they are represented by dedicated nodes
rather than as applications of `Const`:

```
Forall(binder, body)  Exists(binder, body)  ExistsUnique(binder, body)
And(a,b) Or(a,b) Not(a) Implies(a,b) Iff(a,b)
Eq(a,b) Rel(kind: lt|le|mem|subset|dvd, a, b)
True | False
```

These nodes preserve mathematical structure for the proof engine, for search
and for printing. Each one has exactly one Lean mapping (`lean_backend.md`
§2).

*As implemented* (`lib/src/ir/ir_term.dart`), these are three node families
rather than one class per connective:
- `IrQuant(kind, binder, bound?, body)`, where `kind` is ∀, ∃ or ∃!, and
  `bound` is the set of a bounded quantifier (`∀ x ∈ S`)
- `IrBinary(op, a, b, at?)`, where each op carries its class: logic,
  relation, arithmetic, set, function or type. An order relation (`<`,
  `≤`, `>`, `≥`) keeps the type it compares at in `at` (since 0.115.0),
  as Lean's `@LE.le α _ a b` keeps `α`: the order at `OrderDual(α)` is the
  reverse of the one at `α`, though the checker unfolds the one type to
  the other. A substitution keeps it (`h(a, b)` with `h: (x: α) → (y: α)
  → x ≤ y` compares at `α` whatever `a`'s type). Two relations meet only
  where their `at`s agree `OrderDual` for `OrderDual`, and a call's result
  whose relation would be read at another type once written out is
  refused. `at` is absent where no type was recorded, and is left out of
  equality and of the semantic hash, which the operands and the
  relation's instance already determine. The importer's self-check
  compares it on its own (since 0.125.0). In JSON it is an optional `at`
  member.
- `IrUnary(op, a)`, for `¬`, `-` and `|·|`

The information is the same. One family per arity keeps every traversal
exhaustive and short.

### 2.4 Structure IR

```
IrStructure(ref, params: List<Binder>, parents: List<Term>,
            fields: List<IrField>)
IrField(name, type, kind: data | law)
```

A `law` field has type `Sort(LZero)`. The kind distinguishes laws because
instances must discharge them.

### 2.5 Definition IR

```
IrDefinition(ref, params, type, value, recursion: none | structural(argIndex))
IrAxiom(ref, params, statement)
IrLaw(ref, params, statement)
IrInstance(ref, structure: Term, fieldValues: Map<field, Term>,
           lawObligations: List<ObligationId>)
```

### 2.6 Theorem IR

```
IrTheorem(ref, context: List<ContextEntry>, statement: Term,
          proof: ProofRef?, deps: DepSet)
ContextEntry := Variable(binder) | Hypothesis(binder)   -- Hypothesis.type : Prop
```

## 3. Proof IR

### 3.1 Obligations

```
Obligation(id: ObligationId, context, goal: Term, origin: Origin)
Origin := TheoremStatement(ref) | LawOfInstance(instance, law)
        | DefinitionSideCondition(ref, kind: termination|…)
```

`ObligationId` is the semantic hash of `(context ⊢ goal)` (§6). Two identical
goals share an id, so a proof found once is reused everywhere. This is the
deduplication that brief §7 asks for.

### 3.2 Proof graph

The proof graph is a DAG whose nodes are proof steps and whose edges are
"uses":

```
ProofNode := ByTactic(script: LeanTacticScript, provenance)   -- from `by:`, an AI, or a strategy
           | ByStrategy(name, args)                           -- not yet run
           | ByReference(ConstRef, instantiation)            -- exact use of a lemma
           | Compose(rule, premises: List<ObligationId>)      -- Phase 5 synthesis
ProofEntry(obligation: ObligationId, node: ProofNode,
           status: open | candidate | verified(record) | failed(diag))
```

`status` can become `verified` only through a `VerificationRecord` produced by
the Lean backend. The type makes this impossible to bypass: `verified` takes a
record, and only `lean/` constructs records.

### 3.3 `LeanRaw`

`LeanRaw(text, origin)` is an opaque, explicitly typed escape hatch. It holds
a tactic script from `by:`, an imported Lean construct with no IR equivalent
(fidelity level 1), or a Mathlib term the importer could not reconstruct. It
is never inspected, rewritten or hashed by content alone. Its hash is the
hash of its text, tagged `raw`.

## 4. Typing invariants (checked by `IrValidator` in debug builds and tests)

- `App(f, a)`: `f : Pi(x:A, B)` and `a : A`.
- `Forall`/`Exists` bodies have type `Prop`, and so do `And`/`Or`/… operands.
- Hypothesis binders have a `Prop` type.
- No `MVar` remains in an emitted module.
- Each `ConstRef` resolves in the module's dependency closure.

## 5. Provenance and source mapping

```
Provenance(span: SourceSpan?, origin: authored | elaborated(rule) | imported(leanPos) | generated(by))
```

Elaboration attaches the AST span to each IR node it creates. Lean codegen
records, for every emitted Lean range, the provenance of the IR node that
produced it. That record is the source map (`lean_backend.md` §4).

## 6. Canonical encoding and hashing

- The canonical encoding is a deterministic binary pre-order serialization of the
  canonical form (`semantic_model.md` §5). Strings are UTF-8 with a length prefix,
  integers are LEB128, node tags come from the registry, and bound variables are
  de Bruijn indices. Display names are omitted.
- `semanticHash = "pl2:" + hex(SHA-256(encoding))` (`pl1:` before 0.69.0,
  when the encoding began to η-reduce λs).
- Every type is encoded in canonical form, a declaration's parameter types
  too (since 0.94.0: a definition's, structure's, inductive's or extern's
  parameters were encoded as written, so `∀ x ∈ s: p(x)` and `∀ x: α: x ∈
  s → p(x)` gave one parameter two hashes). A canonical type is its own
  canonical form, so only a declaration with a parameter that was not
  canonical changed its hash, and the prefix stayed `pl2:`.

## 7. Serialization and versioning

Two formats share one schema:

- **JSON (`.pl-ir.json`)**, for inspection and AI agents. `prooflang inspect --format ir`
  prints it. *Implemented in Phase 2* (`lib/src/ir/ir_json.dart`):
  - modules and declarations are encoded
  - **terms are also decoded**, since a term is what an agent sends back
  - every benchmark term is tested to round-trip

  Declaration decoding is added when a consumer needs it, which is the
  importer (Phase 4).
- **Binary (`.plir`)**, for the build cache. **Deferred to roadmap task 3.7**:
  only the incremental build reads it, and writing a container before then
  would be speculative. Phase 2 implements the canonical binary *encoding*
  used for hashing (§6), whose rules the container will reuse.

The binary format adopts the rules of ApolloVM's `.avma` format
(`../apollovm_dart/doc/ast_binary_format.md`):

- Header: magic `\0PLI`, then `formatVersion` (u16), `minReaderVersion` (u16) and flags.
- Body: sections framed as (LEB128 id, LEB128 size). Readers skip unknown
  sections and ignore trailing fields in known ones.
- Node tags are **append-only**. Removed tags go to a `retired` list and are never reused.
- Enums are stored **by name**, never by index.
- Derivable data such as parent links and types recomputable by the validator is
  not stored.
- Trailer: a CRC-32. Signing is optional and pluggable. This is not trust:
  verification is always re-established by Lean.
- `minReaderVersion` rises only for changes that old readers cannot skip.
