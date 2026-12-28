# ProofLang semantic model

Deliverable 3, part 1. This document covers what ProofLang programs *mean*,
independently of how they are written or which backend checks them.
`type_system.md` covers typing.

## 1. Principle: meaning is separate from text

The AST records *how something was written*. The semantic model records
*what was said*. Elaboration maps one to the other, and many ASTs map to the
same semantic object. Identity, hashing, dependency tracking and AI
interfaces work on semantic objects, never on text.

## 2. Semantic objects

| Object | Content |
|---|---|
| **Module** | qualified name, imports (resolved modules), declarations in order |
| **Constant** | name, type, optional value (a definition) or none (an axiom or field) |
| **Definition** | constant + parameters + body; `recursive` flag + structural decreasing argument |
| **Predicate** | a definition whose result type is `Prop` |
| **Set** | a term of type `Set α`; a set builder elaborates to `{x : α \| P x}` |
| **Theorem** | name, context (binders + hypotheses), statement (a `Prop`), proof status |
| **Law** | a named, parameterized `Prop` template |
| **Structure** | name, parameters, parents, fields (data) and laws (`Prop` fields) |
| **Instance** | a structure + field values + one proof obligation per law |
| **Axiom** | name, statement. Always **explicitly declared**. Propagated to dependants |
| **Proof obligation** | context ⊢ goal, plus its origin (theorem, law instance, or definition side condition) |

### 2.1 Context and assumptions

A **context** is an ordered telescope of entries:

- `variable x : T`, from binders
- `hypothesis h : P`, from typed binders of `Prop` type or anonymous `given` lines.
  Anonymous hypotheses get stable generated names `h₁, h₂, …` by position.

Every assumption a theorem depends on is an entry in its own context or an
`axiom` that is transitively referenced. Nothing else can be assumed, and the
`kernel` phase checks this through `#print axioms` (`lean_backend.md` §5).

## 3. Elaboration rules (surface → semantic)

| Surface | Semantic |
|---|---|
| `theorem t(a, b ∈ ℕ): P` | context `[a:ℕ, b:ℕ]`, statement `P` |
| `theorem t: ∀ a, b ∈ ℕ: P` | context `[]`, statement `∀ a:ℕ, ∀ b:ℕ, P` |
| `given: … prove: P` | context from the given items, statement `P` |
| `x ∈ T` where `T : Type u` | binder `x : T` |
| `x ∈ S` where `S : Set α` | binder `x : α` + hypothesis `x ∈ S` (a bounded quantifier) |
| `∃ x ∈ S: P` | `∃ x : α, x ∈ S ∧ P` (Lean's convention for bounded ∃) |
| `f(a, b)` | curried application `f a b` |
| `{a, b}` | `insert a {b}` (Mathlib's `Set` literal) |
| `|x|` | `abs x` (default). A later edition may resolve norms by type class |
| `a ∈ S` with `a` already bound, in `given:` | hypothesis |
| `NaturalNumbers` and `ℕ` | the same constant (see the std prelude) |

**Theorem identity ignores the context/∀ split.** The canonical form
(§5) moves leading context binders into the statement. As a result,
`theorem t(a ∈ ℕ): P` and `theorem t: ∀ a ∈ ℕ: P` have the same semantic hash,
as required by brief §6. The generated Lean also keeps the author's split,
because it affects how Lean users call the theorem.

## 4. Names, scopes and modules

- **Scopes**, from inner to outer: local binders → declaration parameters →
  the current module → explicitly imported modules → the prelude
  (`std/Prelude`, imported implicitly).
- Shadowing a local binder is allowed, with a warning. A declaration that duplicates
  another in the same module is an error (`PL2002`).
- **Ambiguity is an error, never a guess.** If two imports provide `foo`, an
  unqualified `foo` is `PL2003` with both candidates listed as related spans.
- A dotted name `A.B.c` first resolves as a qualified name, then as field
  access on `A.B`.
- **Import cycles** are `PL2004`. Modules are elaborated in topological order.
- Names imported from Lean (Phase 4) and prelude names map to Lean constants
  through the std mapping table. They are never matched by textual coincidence.

## 5. Canonical form and semantic identity

The canonical form of a declaration is its IR after these steps:

1. **Context hoisting:** the context `[x:T, h:P] ⊢ Q` becomes `∀ x:T, P → Q`.
2. **Alpha normalization:** bound variables become de Bruijn indices, so names do not
   matter.
3. **Spelling erasure:** operators are already token kinds, and aliases of std names
   resolve to one constant.
4. **Literal canonicalization:** numerals are stored in arbitrary-precision decimal
   form.
5. **η-reduction** (since 0.69.0): `λ x ↦ f(x)`, with `x` not in `f`, is `f`.
   And **β-reduction** (since 0.148.0): a λ applied to arguments is its body at
   them.
   Lean's definitional equality has η, and an elaboration may reach either
   form (`Sigma(β)`, or Lean's `Sigma(fun i => β i)`).
6. **Projection reduction** (since 0.85.0): a projection extern (`extern …
   projects field N of Ctor`) applied to its constructor is hashed as the
   field. A Lean term may keep the redex where an elaboration solves the
   field: `PLift.up`'s implicit type `β (PLift.down (PLift.up a.1))`
   against `β(a.1)`. Only externs with that clause reduce. The clause is
   left out of the extern's own hash, but a dependent statement holding
   the redex hashes differently with and without it. No module before
   0.85.0 could state the clause, so a module that does not use it hashes
   as before and the prefix stays `pl2`. A module re-imported by 0.85.0
   gains the clause, and its statements holding a redex hash anew.

It is deliberately **not** normalized further. For example, `a + b` and `b + a`
are *different* statements. Equality modulo proof is a theorem, not an
identity.

**Semantic hash** = `SHA-256(canonical binary encoding)`, written `pl2:<hex>` (`pl1:` before 0.69.0's η-reduction)
(the version prefix allows the encoding to evolve). The hash covers the
statement, the types and the referenced constants by their own identities. It
excludes the proof, spans and names of bound variables. The declaration's own
name is excluded too, so that renaming does not change identity. Name-to-hash
lookup is a separate table.

## 6. Dependencies

Each declaration records:
- `statementDeps`: the constants used in its type or statement
- `proofDeps`: the constants used by its proof, known only once a proof exists and
  is extracted from the verified Lean term
- `axiomDeps`: the axioms reachable through either

`prooflang inspect --format dependencies` prints these, and they feed
incremental builds (`architecture.md` §6).

## 7. Normalization and rewriting

The IR supports transformations, and each one must be *justified*. Either it
is definitional, and so checkable by Lean's `rfl`, or it is backed by a named
theorem that is recorded in the proof graph. Edition 1 ships only these:

| Rewrite | Justification | Used for |
|---|---|---|
| context hoisting (§5.1) | definitional (Π-type currying) | identity |
| alpha normalization | definitional | identity |
| bounded-quantifier expansion (`∀ x ∈ S, P` ↔ `∀ x, x ∈ S → P`) | definitional in Mathlib | Lean output |
| `≠` to `¬ (=)`, `>` to flipped `<`, `≥` to flipped `≤` | definitional in Lean core | canonical form |

The fourth row is applied to the canonical form only, never to the generated
statement, so authors see their own `>` in Lean.

No further simplification (for example ring normalization) is applied to
**statements**. Such rewrites belong to the proof engine (Phase 5), where they
produce proof steps rather than changing what is being proved.
