# ProofLang language specification — edition 1

Status: **normative for Phase 1** (lexer and parser). The sections that describe
meaning (§9) are informative here and normative in `semantic_model.md`.

ProofLang source files use the extension `.prooflang` and are UTF-8 encoded.

## 1. Design rules that shape the syntax

1. **Mathematical notation first, ASCII always possible.** Every Unicode
   operator has an ASCII spelling that produces the *same token kind*, so the
   two spellings are indistinguishable after lexing (§3.4). Tooling never has to
   care which one an author typed.
2. **Indentation is structure.** A line ending in `:` opens a block; the block
   is the following, more-indented lines. This is what lets `given:`/`prove:`
   and nested quantifiers read like textbook mathematics.
3. **What is established is separate from how it is proved.** `theorem` states,
   `proof` proves. A theorem with no proof is an *open obligation*, never
   silently assumed.
4. **Lean is not reinterpreted.** A `by:` block holds Lean tactic text that is
   carried through verbatim (§3.7). ProofLang does not define a tactic
   language of its own in edition 1.

## 2. Source structure

```
module      ::= moduleHeader? import* declaration* EOF
moduleHeader::= 'module' qualifiedName NEWLINE
import      ::= 'import' qualifiedName NEWLINE
qualifiedName ::= IDENT ('.' IDENT)*
```

How a module gets its name depends on whether it is part of a project:

- **In a project**, meaning a directory tree with a `prooflang.toml` at its root,
  a module is named by its path relative to the root
  (`Foundations/Sets.prooflang` → `Foundations.Sets`). A header, if present,
  must agree with the path (`PL2001`). `import A.B` loads `A/B.prooflang`.
- **Loose files** have no `prooflang.toml` above them, like `example/benchmark/`.
  The header names the module, and the path is the fallback when there is no
  header. An import resolves first among the files given on the command line,
  then by path. This is what lets numbered example files such as
  `01_addition_commutative.prooflang` declare `module Benchmark.AdditionCommutative`.

The module system checks these rules (`lib/src/semantics/project.dart`); the
parser does not.

## 3. Lexical structure

### 3.1 Whitespace, lines and comments

- Spaces separate tokens. **Tab characters in indentation are an error**
  (`PL1004`), because two editors never agree on their width and indentation
  is meaningful.
- `--` starts a line comment. `/- … -/` is a block comment and nests. These
  match Lean so that Lean authors read ProofLang comments without surprise.
- A line containing only whitespace and comments is ignored for layout.

### 3.2 Layout: NEWLINE, INDENT, DEDENT

The lexer produces raw tokens; a layout pass then inserts structure tokens:

- The *indentation* of a logical line is the column of its first token.
- At the start of each logical line, compared with the indentation stack:
  greater → `INDENT` (push); smaller → one `DEDENT` per popped level, and the
  new indentation must equal an enclosing level (`PL1005` otherwise).
- Each logical line that contains tokens ends with `NEWLINE`.
- **Inside `(`, `[`, `{`** line breaks are ignored.
- **Continuation:** a line break directly after a binary operator or `,` does
  not end the logical line. This allows
  ```
  prove:
      a > 0 ∧
      b > 0
  ```
- At end of file: a final `NEWLINE` if needed, all pending `DEDENT`s, `EOF`.

### 3.3 Identifiers and keywords

```
IDENT ::= identStart identPart* '\''*
identStart ::= Unicode letter | '_' | one of ℕ ℤ ℚ ℝ ℂ
identPart  ::= identStart | digit | Unicode subscript digit (₀–₉)
```

**Hard keywords** (cannot be identifiers):

```
module import definition theorem proof structure instance law axiom
match if then else fun forall exists by true false
and or not implies iff in notin subset union inter times compose divides
```

**Soft keywords** (keywords only where the grammar expects them, ordinary
identifiers elsewhere): `given prove strategy laws extends extern from class
inductive mutual coercion have calc let mod termination_by decreasing prod
sum unfolds to projects field of`.
- `unfolds to` (since 0.65.0) introduces a transparent extern's body (§4),
  only after an extern's Lean name or `from` module.
- `projects field N of` (since 0.85.0) introduces a projection extern's
  constructor (§4), in the same place, before any `unfolds to`.
- `extern`, `class`, `inductive`, `mutual inductive` and `coercion` start a
  declaration only at the start of a top-level line, followed by a name;
  so do `mutual definition` and `mutual theorem` (since 0.53.0).
  `extern class` is an extern of a Lean typeclass (§4). They were added
  within edition 1, which §10 allows for soft keywords only.
- `have` starts a claim only at the start of a proof line, followed by a
  name and `:`. `calc` starts a calculation only as a proof step followed
  by `:` (§6.2).
- `let` starts a local definition only when followed by a name and `:=` or
  `:` (§5.2).
- `mod` is a keyword only inside `≡ … (mod n)` (§5.1).
- `termination_by` and `decreasing by:` are keywords only on the trailing
  lines of a definition's block body (§4).
- `prod` and `sum`, the ASCII spellings of `∏` and `∑` (§5.2), start a big
  operator only when followed by a name and `∈`, so `sum(a, b)` remains an
  ordinary call.

Keeping these soft avoids taking common mathematical names away from authors.

`Type`, `Prop`, `Set`, `ℕ`, `NaturalNumbers` and so on are **not** keywords. They are
ordinary names that the standard prelude (Phase 2) resolves.

### 3.4 Operators and their ASCII aliases

| Token kind | Unicode | ASCII |
|---|---|---|
| forall | `∀` | `forall` |
| exists | `∃` | `exists` |
| existsUnique | `∃!` | `exists!` |
| lambda | `λ` | `fun` |
| mem | `∈` | `in` |
| notMem | `∉` | `notin` |
| subset | `⊆` | `subset` |
| and | `∧` | `and` |
| or | `∨` | `or` |
| not | `¬` | `not` |
| implies | `→` | `->`, `implies` |
| iff | `↔` | `<->`, `iff` |
| neq | `≠` | `!=` |
| le | `≤` | `<=` |
| ge | `≥` | `>=` |
| union | `∪` | `union` |
| inter | `∩` | `inter` |
| product | `×` | `times` |
| compose | `∘` | `compose` |
| divides | `∣` (U+2223) | `divides` |
| congruent | `≡` | `===` |
| factorial (postfix) | `!` | `!` |
| mapsTo | `↦` | `=>` |
| bigProd | `∏` | `prod` (soft, §3.3) |
| bigSum | `∑` | `sum` (soft, §3.3) |

ASCII-only operators: `= < > + - * / % ^ \ :=` and punctuation
`( ) [ ] { } , : . |`.

`×` deliberately has no symbolic ASCII alias: `*` would be ambiguous between
multiplication and product types, and the parser does not know which
expressions are types.

`!=` is still `≠`: the lexer reads the longest operator, so a postfix `!`
directly followed by `=` needs a space (`n! = m` or `(n!) = m`).

### 3.5 Literals

```
NAT      ::= digit+                       -- 0, 42
DECIMAL  ::= digit+ '.' digit+            -- 3.14  (a '.' not followed by a digit is field access)
DURATION ::= digit+ ('ms' | 's' | 'm' | 'h')  -- 30s, 500ms; only meaningful in strategy arguments
STRING   ::= '"' (char | '\"' | '\\' | '\n')* '"'
```

Natural literals have arbitrary precision.

### 3.6 Source positions

Every token and every AST node carries a span (start and end offset). Lines
and columns are 1-based. **Columns count Unicode code points**, not UTF-16 units
or bytes, so `ℝ` and `𝔽` each occupy one column in diagnostics.

### 3.7 Raw tactic blocks

When the lexer reads the keyword `by` immediately followed by `:`:

- If the rest of the physical line is not blank, it is captured verbatim as one
  `RAW_TACTIC` token (inline form): `by: exact Nat.add_comm a b`.
- Otherwise the following lines that are more indented than the line holding
  `by`, together with the blank lines between them, are captured as one
  `RAW_TACTIC` token. Their common indentation is removed. Comments inside it are
  preserved, because they are Lean comments.

The layout pass does not emit `INDENT`/`DEDENT` for a raw block. Its content
is Lean's business, and its own indentation is meaningful to Lean.

## 4. Declarations

```
declaration ::= definition | theorem | proof | structure | class | inductive
              | instance | law | axiom | extern | coercion

extern     ::= 'extern' 'class'? IDENT ('.' '{' IDENT (',' IDENT)* '}')? params? '→' expr⁶¹ '=' leanName ('from' qualifiedName)? ('projects' 'field' NAT 'of' IDENT)? ('unfolds' 'to' expr)? NEWLINE
               -- expr⁶¹: parsed above the relations, so '=' ends the type
               -- '.{u, v}' (since 0.142.0): its universe parameters
leanName   ::= qualifiedName | STRING
               -- STRING (since 0.64.0): a dotted Lean name with a part that
               -- is no ProofLang identifier ("Bool.true"); each part a Lean
               -- name part (a letter or '_', then letters, digits, _ ' ! ?
               -- and subscripts), copied into the generated Lean as it is
class      ::= 'class' IDENT params? ('extends' expr (',' expr)*)? ':'
               NEWLINE INDENT structureMember+ DEDENT    -- soft keyword
inductive  ::= 'mutual'? 'inductive' IDENT params? ('→' expr)? ':'
               NEWLINE INDENT constructor+ DEDENT       -- soft keywords
constructor ::= IDENT params? ('→' expr)? NEWLINE       -- result type: indexed families
coercion   ::= 'coercion' expr NEWLINE                  -- soft keyword

definition ::= 'mutual'? 'definition' IDENT params? ('→' expr)? ':' (body | recursiveBody)
recursiveBody ::= NEWLINE INDENT expr NEWLINE
                  ('termination_by' expr NEWLINE)?
                  ('decreasing' 'by' ':' RAW_TACTIC NEWLINE)?
                DEDENT
theorem    ::= 'mutual'? 'theorem' IDENT params? ':' (body | givenProve)
axiom      ::= 'axiom'      IDENT params? ':' body
law        ::= 'law'        IDENT params? ':' body
proof      ::= 'proof'      IDENT ':' proofBody
structure  ::= 'structure'  IDENT params? ('extends' expr (',' expr)*)? ':'
               NEWLINE INDENT structureMember+ DEDENT
instance   ::= 'instance'   IDENT ':' expr ':'
               NEWLINE INDENT instanceMember+ DEDENT

params     ::= '(' (param (',' param)*)? ')'
param      ::= binder | '{' IDENT (',' IDENT)* (':' | '∈') expr '}'   -- implicit
body       ::= expr NEWLINE                       -- inline
             | NEWLINE INDENT expr NEWLINE DEDENT -- block

givenProve ::= NEWLINE INDENT
                 'given' ':' NEWLINE INDENT givenItem+ DEDENT
                 'prove' ':' body
               DEDENT
givenItem  ::= binder NEWLINE | expr NEWLINE

proofBody  ::= proofStep NEWLINE | NEWLINE INDENT proofStep NEWLINE DEDENT
             | NEWLINE INDENT haveStep+ (proofStep NEWLINE)? DEDENT  -- §6.1
haveStep   ::= 'have' IDENT ':' expr NEWLINE (INDENT proofStep NEWLINE DEDENT)?
proofStep  ::= 'strategy' IDENT ('(' (namedArg (',' namedArg)*)? ')')?
             | 'by' ':' RAW_TACTIC
             | 'calc' ':' NEWLINE INDENT expr NEWLINE calcLink+ DEDENT  -- §6.2
calcLink   ::= relation expr⁶¹ NEWLINE (INDENT proofStep NEWLINE DEDENT)?
relation   ::= '=' | '<' | '≤' | '>' | '≥' | '⊆' | '∣' | '↔'
namedArg   ::= IDENT '=' (expr | '[' expr (',' expr)* ']')

structureMember ::= IDENT ':' expr NEWLINE                 -- field
                  | 'laws' ':' NEWLINE INDENT lawItem+ DEDENT
lawItem    ::= IDENT ('(' args ')')? (':' expr)? NEWLINE

instanceMember ::= IDENT ':=' expr NEWLINE                 -- field value
                 | 'laws' ':' NEWLINE INDENT (IDENT ':' proofBody)+ DEDENT
```

Notes:

- `definition` with no parameters defines a constant:
  `definition golden_ratio → ℝ: (1 + sqrt(5)) / 2`.
- Parameters of a theorem are universally quantified: `theorem t(n ∈ ℕ): n + 0 = n`
  means the same thing as `theorem t: ∀ n ∈ ℕ: n + 0 = n`. Both spellings have the same
  semantic identity (§9).
- `law` declares a reusable, parameterized proposition (for example
  `associative(op)`), which a structure's `laws:` can reference by name.
- `axiom` is the **only** way to introduce an assumption globally. It is
  recorded in every dependent theorem's verification record.
- `extern NatPrime(p ∈ ℕ) → Prop = Nat.Prime from Mathlib.Data.Nat.Prime.Defs`
  gives a ProofLang name and type to an existing Lean/Mathlib constant, so
  statements can mention it. It is **not** an assumption:
  - The generated Lean makes Lean check that the constant, applied to the
    parameters, has exactly the declared type.
  - If Lean rejects that, every obligation in the module fails.
  - References are written as the Lean name, and the `from` module is
    imported.
  - A Lean name with a part that is no ProofLang identifier is written as
    a string (since 0.64.0): `extern BoolTrue → Bool = "Bool.true"`. Each
    part must still be a Lean name part, so a string can only name a
    constant.
  - The identity of an extern is the Lean constant, not its ProofLang name.
    An extern naming the same Lean constant, with the same type, as a
    standard-library entry *is* that entry: `extern NatPrime(p ∈ ℕ) → Prop =
    Nat.Prime` hashes like the prelude's `Prime`. Since 0.90.0
    `import-lean` hashes the externs it declares by the same rule
    (`extern SetImage(…) = Set.image`, for an image applied short).
  - A function-typed result needs parentheses: `→ (ℕ → ℕ)`.
  - **Transparent externs** (since 0.65.0) state what the Lean constant
    unfolds to: `extern RightInverse(…, g: β → α, f: α → β) → Prop =
    Function.RightInverse unfolds to LeftInverse(f, g)`.
    - The body is elaborated under the parameters at the declared type, and
      may mention only earlier declarations.
    - The type checker unfolds the extern where Lean would. It does so only
      once comparing the terms as they are has failed, and only when that
      attempt solved nothing. A hypothesis of type `RightInverse(g, f)` then
      passes where `LeftInverse(f, g)` is expected.
    - Since 0.73.0 it also unfolds a value's type where the value is applied
      and that type is no function type: `H: DecidableRel(r)` applies to
      two arguments, as Lean's elaborator unfolds it. The prelude's
      `Surjective` and `Bijective` unfold the same way, to Lean's
      definitions, so `h: Surjective(f)` applies to a `b: β`.
    - The generated Lean checks the claim with `rfl`, so a wrong body fails
      the module, like a wrong type does.
    - The body is not part of the extern's identity: its semantic hash
      leaves it out.
    - Since 0.148.0 a proof in the body may be left to Lean, `_`: `extern
      Three → Checked = Foo.three unfolds to CheckedMk(3, _)`. Which proof the
      constant has does not matter, as two proofs of one proposition are
      equal, and Lean's `rfl` finds it. Where data is expected it is `PL3009`,
      since a hole there would make the body say nothing. `_` is no expression
      anywhere else.
  - **Recursive externs** (since 0.88.0) are transparent externs whose
    body is a `match` that mentions the extern itself. They state a
    structurally recursive Lean definition's equations:

    ```
    extern NatIterate({α: Sort(u)}, op: α → α, n ∈ ℕ, a: α) → α = Nat.iterate unfolds to match n:
        0 ↦ a
        k + 1 ↦ NatIterate(op, k, op(a))
    ```

    - Only a `match` body's arms may mention the extern, not its matched
      values. Anywhere else the name is `PL3008`, as for a definition
      without a declared result type. An arm that does not shrink its
      argument is accepted (Lean's check holds for it); the checker's
      unfolding budget stops it.
    - The type checker unfolds the extern only where the match reduces:
      every arm up to the chosen one is decided by the arguments.
      `NatIterate(f, 0, x)` is `x`, `NatIterate(f, 2, x)` is `f(f(x))`,
      and `NatIterate(f, n + 1, x)` is `NatIterate(f, n, f(x))`. At a
      variable `n` the extern stays as it is, so unfolding terminates.
    - The patterns it reduces are those at ℕ: variables, numerals and
      `p + c`. Arms with constructor patterns do not reduce yet.
    - The generated Lean checks every arm (`by split <;> rfl`): at a
      variable the equation is no definitional one, but each arm is at
      its pattern. A wrong arm fails the module.
    - `import-lean` writes such a body for a structurally recursive Lean
      definition, from its equation lemmas (`Nat.iterate.eq_1`, `eq_2`),
      when every arm is one the checker reduces.
  - **Projection externs** (since 0.85.0) state that the Lean constant is
    a structure's projection function: `extern PLiftDown({α: Sort(u)},
    self: PLift(α)) → α = PLift.down projects field 1 of PLiftUp`.
    - The extern's last parameter is the structure value, and the ones
      before it are the structure's parameters. The constructor must be an
      extern whose parameters are the structure's, then the fields. Fields
      count from 1, as in `p.1`. A clause of any other shape, or one naming
      a parameter or the extern itself, is `PL2020`. An unknown name is
      `PL2006`, as anywhere.
    - A field that is a function may have its arguments as parameters after
      the structure value (since 0.144.0), as Lean's `Functor.obj` does:
      `extern Obj(…, self: Functor(C, D), X: C) → D = CategoryTheory.Functor.obj
      projects field 1 of FunctorMk`. The structure value is the last
      parameter whose type is the constructor's result.
    - The type checker reduces the projection applied to its constructor
      to the field, as Lean does: `PLiftDown(PLiftUp(x))` is `x`. It does
      so only once comparing the terms as they are has failed, like an
      unfolding. The semantic hash also reads the redex as its field.
    - The generated Lean checks the claim with `rfl` over the constructor's
      parameters, so a wrong field or constructor fails the module.
    - The clause is not part of the extern's own semantic hash. A
      dependent's hash does depend on it: a statement holding the redex
      hashes as its field only with the clause.
    - `import-lean` writes the clause for a Lean projection function whose
      constructor the import already has.
- **Implicit parameters.** `{α: Type}` in a parameter list is inferred at
  each use and never passed: `twice({α: Type}, f: α → α, x ∈ α)` is called
  as `twice(f, x)`. A **Greek letter** (`α`, `β₁`, `γ'`) that a signature uses
  but never binds, and that is not a global name, is **auto-bound** as
  `{α: Type}`, in order of first use. Only Greek letters are auto-bound, so
  a misspelt ordinary name stays an error (`PL2006`). A definition's body is
  not part of its signature.
- **`class Name(params):`** declares a typeclass, written like a structure.
  - A parameter whose type is the class, like `inst: MyMonoid(α)`, is an
    instance parameter, and Lean finds it by instance search.
  - Its fields are global functions. `op(unit, a)` uses the instance in
    scope, and `MyMonoid.op` names the field explicitly. A field is also
    exported under its bare name unless the module already declares that
    name.
  - `instance NatAdd: MyMonoid(ℕ):` becomes a Lean `instance`.
- **`inductive Name(params):`** declares a type built only by its
  constructors, one per line: `leaf` or `node(left: Tree(α), value ∈ α,
  right: Tree(α))`.
  - Constructors are functions with the type's parameters implicit, so
    `node(leaf, 1, leaf)` is a `Tree(ℕ)`.
  - In `match`, a name or call that resolves to a constructor is a
    constructor pattern, unless a local variable has that name.
  - Lean checks strict positivity and the termination of recursive
    definitions over the type.
- **Indexed families.** `inductive Vec(α: Type) → ℕ → Type:` declares a
  type with an index after its parameters. A constructor says which index
  it builds with a result type: `cons({n ∈ ℕ}, x ∈ α, xs: Vec(α, n)) →
  Vec(α, n + 1)`. Without one, a constructor builds the type applied to its
  parameters. In `match` on an indexed family, only the parameters are
  unified with the scrutinee's type, and Lean refines the indices.
- **Reflexive types.** A constructor field may be a function into the
  type: `lim(f: ℕ → Ord)` has one child per natural number. A `match`
  recurses through it by applying the field (`lim(f) ↦ lim(fun n ↦
  double(f(n)))`), and `induction` on such a value has, for that field,
  a hypothesis about every child (`∀ n, P(f(n))`).
- **Mutual inductives.** Consecutive `mutual inductive` declarations form
  one group whose types may refer to each other (`Even`/`Odd` trees). They
  are generated as one Lean `mutual … end` block.
- **Mutual definitions and theorems** (since 0.53.0). A run of
  consecutive `mutual definition`s in the source is one group whose
  members may call each other (a tree's size calls its forest's, and
  back). Each member declares its result type. A run of `mutual theorem`s
  is one group too, proved together: any other declaration, a `proof`
  included, ends a run. Each group is one Lean `mutual … end` block,
  whose recursion Lean checks is structural. `strategy induction(on = t)`
  on a theorem of a group is a *mutual induction*: each constructor case
  has, for every field whose type another theorem of the group is about,
  that theorem at the field. Such a theorem is about one variable of a
  type without indices (`mutual theorem t(x: T): …`), after any variables
  every theorem of the group shares, which the type may mention (since
  0.68.0: `mutual theorem count_copy(α: Type, r: Rose(α))`; each hypothesis
  passes them on). `on` names that last variable, and no two theorems of a
  group are about the same type.
- **Termination.** A definition whose recursion is not structural states
  what decreases, on the trailing lines of its block body:
  `termination_by m - i`. When Lean's default proof of the decrease fails,
  `decreasing by: tactics` gives it. Both pass to Lean unchanged
  (`termination_by` / `decreasing_by`) and do not change the definition's
  semantic hash.
- **Universes.** `Type(u)` and `Sort(u)` take a level: a name (`u`, a
  universe variable, bound implicitly by its first use), a natural, `l + n`
  or `max(a, b)`. `Type` is `Type(0)` and `Prop` is `Sort(0)`. The generated
  Lean declares `universe u v` for the names a module uses.
- **Stated universe levels** (since 0.142.0), as Lean writes them:
  `Cardinal.{u}`, `Small.{w, v}(α)`. Usually the arguments tell a constant's
  levels. But `α` does not tell the `w` of `Small.{w, v}(α)` ("`α` is
  equivalent to a type in `Type(w)`"), and `Cardinal.{u}` has no argument.
  - An extern declares its universe parameters, all of them, in the order
    Lean has them: `extern Small.{w, v}(α: Type(v)) → Prop = Small`. The
    generated Lean checks the declared type at that order.
  - A use of one states every level, or none; none leaves them all to Lean,
    as before 0.142.0. The levels stated are part of the statement:
    `Small.{w, v}(α)`, `Small.{v, v}(α)` and `Small(α)` have different
    semantic hashes.
  - Levels for a constant that declares none, another number of them, a
    parameter declared twice, and one the extern's type mentions and its list
    leaves out are `PL2021`.
  - ProofLang's own definitions and theorems declare no levels.
  - The native prover proves nothing about an extern that declares its
    levels: that needs Lean.
- **Numbers of different types** meet as in Lean. An arithmetic
  expression, or the two sides of a comparison, takes the largest number
  type among its parts (ℕ → ℤ → ℚ → ℝ → ℂ) and the expected type, and each
  smaller part is cast on its own. `1 / (n + 1) = x` with `n ∈ ℕ`, `x ∈ ℝ`
  is real division, `1 / (↑n + 1)`. For natural division cast afterwards,
  write `(1 / (n + 1) : ℕ)`. Details are in `doc/type_system.md`.
- **A number in a ring** (since 0.136.0). `(n: R)` at `n ∈ ℕ` or `n ∈ ℤ`
  is Lean's cast `↑n`, where `R` has an instance in scope of a class that
  gives it (`i: Ring(R)`, `Field`, an extern of Mathlib's `Semiring` or
  `AddMonoidWithOne`, …), or is a type with a cast of its own: externs of
  `ENat`, `NNReal`, `ENNReal`, `EReal`, `NNRat`, `ZMod`, `Cardinal` and
  `Ordinal`, a function type or a square matrix whose values have one (a
  matrix's indices need decidable equality too, and its values a zero). Since
  0.138.0 also a `Polynomial(R)`, from ℤ where `R` is a ring, and a
  `WithBot(R)` or `WithTop(R)`, from ℕ alone, where `R` has one: `(n:
  WithBot(ℕ))`, a polynomial's degree. Since 0.162.0 also an `RCLike` field, the
  ring of integers of a number field, a `ZNum` and, from ℕ alone, a `Num`; an
  `MvPolynomial(σ, R)` and a `MonoidAlgebra(R, M)` or `AddMonoidAlgebra(R, M)` of a
  monoid `M`, as a polynomial; and a `Quaternion(R)` over a ring. A
  `coercion f` declared from ℕ or ℤ to `R` is used instead. A cast is
  never inserted unasked: `x * n` at `x: R` is an error. Arithmetic states
  its own type, `((n - 1: ℕ): R)`, since Lean reads `(n - 1 : R)` as `↑n -
  1`, which is `(n: R) - 1`. `(3: R)` is the numeral of `R`, as before.
- **Matrices.** `Matrix(m, n, α)` takes types of any universes since 0.136.0
  (`Type` alone before), and a matrix is a function of its indices: `M(i, j)`
  is its entry, `M(i)` its row. `det(M)` takes its instances in braces,
  `det{d}(M)`. `*` is of one type, so of square matrices; a product `m × n`
  by `n × o` is Lean's `HMul.hMul`, declared as an extern.
- **`coercion f`** makes a one-argument function `f: A → B` apply
  automatically wherever a `B` is expected and an `A` is given, as the
  number tower ℕ → ℤ → ℚ → ℝ → ℂ does. It chains with the tower (an `A`
  where a `ℝ` is expected becomes `↑f(a)` when `B` is ℕ). It is visible in
  its own module and in the modules that import it, and becomes a Lean
  `instance : Coe A B`.
- **`extern class Name(params) → Type = Lean.Class`** names a Lean typeclass
  that the prelude does not provide, such as Mathlib's `Max`. A parameter
  whose type is that class is an instance parameter, as for a ProofLang
  `class`. The importer writes these for the classes of instance
  parameters. Since 0.71.0 this includes a class of propositions
  (`extern class Nonempty(α: Sort(u)) → Prop`) and a family of instances
  (`(x: α) → Decidable(P(x))`, `∀ i: Nonempty(α(i))`). A Lean argument of a
  class type that Lean passes explicitly (`Classical.choice : Nonempty α →
  α`) has no ProofLang spelling.
- `class`, `inductive`, `mutual`, `coercion`, `extern`, `have`, `calc`,
  `let`, `prod` and `sum` are soft keywords (§3.3).

### 4.1 Binders

```
binder ::= IDENT (',' IDENT)* (('∈' | ':') expr)?
```

- `a, b ∈ ℝ` is a *membership binder*. Its domain may be a type (`ℝ`) or a set
  (`Evens`); semantic analysis decides which (§9).
- `x: T` is a *typed binder*. Because propositions are types, `h: a > 0` is the
  same construct as a binder whose type is a proposition. In a `given:` block that
  is how a hypothesis is named.
- `x` alone is an *untyped binder*. Its type is inferred, and inference must
  succeed or it is an error.
- In a `given:` block, a line that is not a binder is an anonymous hypothesis.
  A line `a ∈ S` where `a` is **already bound** is a hypothesis (membership),
  and where `a` is **not yet bound** it is a binder. The parser records
  the form (`GivenBinder` with kind `membership`), and semantic analysis resolves
  which one it is. This is a deliberate, documented ambiguity: it matches how
  mathematicians write "let a ∈ S".

**Binder kinds** (since 0.75.0 in parameter lists `{α: Type}`, since 0.77.0
in `∀` and for explicit parameters):

```
paramBinder  ::= binder | '{' IDENT (',' IDENT)* (':' | '∈') expr '}'
               | '(' IDENT (',' IDENT)* ':' expr ')'
forallBinder ::= binder | '{' IDENT (',' IDENT)* ':' expr '}'
               | ('⦃' | '{{') IDENT (',' IDENT)* ':' expr ('⦄' | '}}')
```

- **Implicit,** `{x: T}`: inferred at each use, never passed. In a
  parameter list since 0.75.0; in a `∀` (Lean's `∀ {x : T}, P`) since
  0.77.0: `h: ∀ {a, b: α}: p(a, b) ↔ q(a, b)`.
- **Strict implicit,** `⦃x: T⦄` (ASCII `{{x: T}}`), in a `∀`: Lean's
  `∀ ⦃x : T⦄, P`, inferred only once an explicit argument after it is
  given. `Psup: ∀ ⦃x, y: α⦄: P(x) → P(y) → P(max(x, y))`.
- **In a Π type** (since 0.79.0): `{x: T} → B` and `⦃x: T⦄ → B` (ASCII
  `{{x: T}} → B`), as `(x: T) → B` is an explicit one: Lean's `{x : T} →
  B`, a function taking `x` implicitly (`f: {i: ι} → α(i) → β(i)`).
- **Applied:** a hypothesis of a `∀` (or `→`) type is a function, as in
  Lean (since 0.79.0): `Psup(hx, hy)` fills `x` and `y` and takes `hx`,
  `hy`. Against an expected type with an implicit binder, `∀ {a: α}: P`,
  a term is read under it, as Lean introduces the binder
  (`propext` as `∀ {a, b: Prop}: (a ↔ b) → a = b`).
  A λ may write it itself (since 0.144.0): `λ {x: α} ↦ b` is of the type
  `{x: α} → β`, and `λ ⦃x: α⦄ ↦ b` of `⦃x: α⦄ → β`, as Lean's `fun {x} =>
  b`. Such a binder states its type.
  Since 0.140.0 so is a proof of an inclusion or of a negation: `h(hx)`, with
  `h: s ⊆ t` and `hx: x ∈ s`, proves `x ∈ t`, and with `h: x ∉ s` it proves
  `false` (so do `h: a ≠ b` at a proof of `a = b`, and `h: ¬p` at one of
  `p`). `S ≤ T` applies as `S ⊆ T` does at sets and at Mathlib's subobjects
  (`Subgroup`, `Submodule`, `Ideal`, `Subalgebra` and the like), not at an
  `UpperSet`, whose order is reversed.
- **Explicit,** `(s: T)` in a parameter list: passed, even where `T` is a
  class. Without parentheses a binder of a class type is an instance,
  found by search (`[s : C α]` in Lean); with them it is Lean's `(s : C α)`
  (`Quotient({α: Sort(u)}, (s: Setoid(α)))`, used as `Quotient(r)`).
  Since 0.94.0 a `∀` takes it too, `∀ (h: Nonempty(α)): P`: Lean's `∀ (h
  : Nonempty α), P`, where a bare `∀ h: Nonempty(α):` is its instance
  binder, `∀ [h : Nonempty α]`.
- The kind is part of the meaning (`∀ {x: α}: P` and `∀ x: α: P` hash
  differently), as Lean's binder information is part of a statement as
  elaborated. Lean's kernel ignores it: the two are the same proposition.

## 5. Expressions

### 5.1 Precedence and associativity

From loosest to tightest. The numbers are the binding powers used by the
Pratt parser (`lib/src/syntax/precedence.dart`).

| Power | Operators | Associativity |
|---|---|---|
| 0 | `∀ … :`, `∃ … :`, `∏ … :`, `∑ … :`, `λ … ↦`, `let … := … :`, `if … then … else`, `match` | prefix; the body extends as far right as possible |
| 10 | `↔` | non-associative |
| 20 | `→` | right |
| 30 | `∨` | right |
| 40 | `∧` | right |
| 50 | `¬` | prefix |
| 60 | `= ≠ < ≤ > ≥ ∈ ∉ ⊆ ∣`, `a ≡ b (mod n)` | non-associative |
| 65 | `×` | right |
| 70 | `∪` | left |
| 75 | `∩ \` | left |
| 80 | `+ -` | left |
| 90 | `* / %` | left |
| 95 | unary `-` | prefix |
| 100 | `^` | right |
| 105 | `∘` | right |
| 110 | call `f(x)`, explicit instance `f{i}`, index `a[i]`, field `a.x`, projection `p.1`, factorial `n!` | postfix |

Consequences worth stating:

- `¬ a = b` is `¬ (a = b)`, and `¬ a ∧ b` is `(¬ a) ∧ b`.
- `-a^2` is `-(a^2)`.
- `A → B → C` is `A → (B → C)`. `→` is both implication and the function type,
  which is the same thing under propositions-as-types.
- **Relation chains** that point one way are sugar for the conjunction of
  their links. `0 < x < 1` means `0 < x ∧ x < 1`, and `a ≤ b < c = d` means
  `a ≤ b ∧ b < c ∧ c = d`, with the same semantic hash. The chainable
  relations are `< ≤ =` or `> ≥ =`, and `=` fits either direction. Any other
  chain is `PL1101`. That covers mixed directions (`a < b > c`), `≠` (`a ≠ b ≠ c`
  does not imply `a ≠ c`), and `∈ ∉ ⊆ ∣`. The canonical printer keeps the
  chain as written.
- **Congruence.** `a ≡ b (mod n)` (ASCII `a === b (mod n)`) is Mathlib's
  `Nat.ModEq`, on naturals (ℤ congruence is not provided yet). The
  `(mod n)` is required. A call is never read into it: in `f(x) ≡ y (mod n)`, the
  `(mod n)` belongs to the congruence, not to `y`.
- **Factorial.** `n!` is Mathlib's `Nat.factorial`. It binds like a call,
  so `2 * n!` is `2 * (n!)` and `(n + 1)!` needs its parentheses.

### 5.2 Grammar

```
expr     ::= prefixForm | binary
prefixForm ::= quantifier | bigOperator | lambda | letExpr | ifExpr | matchExpr
letExpr  ::= 'let' IDENT (':' expr)? ':=' expr ':' (expr | NEWLINE INDENT expr NEWLINE DEDENT)
quantifier ::= ('∀' | '∃' | '∃!') binder (',' binder)* ':' (expr | NEWLINE INDENT expr NEWLINE DEDENT)
bigOperator ::= ('∏' | '∑') IDENT '∈' expr ':' (expr | NEWLINE INDENT expr NEWLINE DEDENT)
lambda   ::= 'λ' (binder (',' binder)* | bracedBinder) '↦' expr
bracedBinder ::= '{' IDENT (',' IDENT)* ':' expr '}'                    -- since 0.144.0
           | ('⦃' | '{{') IDENT (',' IDENT)* ':' expr ('⦄' | '}}')
ifExpr   ::= 'if' expr 'then' expr 'else' expr
matchExpr::= 'match' expr (',' expr)* ':' NEWLINE INDENT (expr '↦' expr NEWLINE)+ DEDENT

postfix  ::= atom ( '(' args? ')' | '{' instArgs '}' | '[' expr ']' | '.' IDENT | '.' NAT | '.' '{' level (',' level)* '}' | '!' )*
level    ::= expr                              -- a universe level, §4 (since 0.142.0)
args     ::= expr (',' expr)*
instArgs ::= args (',' named)* | named (',' named)*          -- §5.3
named    ::= IDENT ':=' expr                                  -- since 0.82.0
atom     ::= IDENT | NAT | DECIMAL | STRING | DURATION | 'true' | 'false'
           | '@' IDENT                            -- §5.4 (since 0.152.0)
           | '(' expr ')'                         -- grouping
           | '(' expr (',' expr)+ ')'             -- tuple
           | '(' expr ':' expr ')'                -- type ascription
           | '(' IDENT (',' IDENT)* ':' expr ')' ('→' | '×') expr  -- dependent Π / Σ
           | '{' IDENT (',' IDENT)* ':' expr '}' '→' expr          -- implicit Π
           | ('⦃' | '{{') IDENT (',' IDENT)* ':' expr ('⦄' | '}}') '→' expr  -- strict-implicit Π
           | '[' IDENT ':' expr ']' '→' expr                       -- instance Π (since 0.109.0)
           | '{' (expr (',' expr)*)? '}'          -- finite set
           | '{' binder '|' expr '}'              -- set builder
           | '|' expr '|'                         -- absolute value / norm
```

How the parser decides ambiguous forms:

- **Bounded relation binders** (quantifiers only, as Lean's binder
  predicates): `∀ ε > 0: P` means `∀ ε, ε > 0 → P`, and `∃ p ≥ n: P` means
  `∃ p, p ≥ n ∧ P`. The allowed relations are `< ≤ > ≥ ≠ ∉ ⊆`; `=` is not
  allowed, as in Lean. The variable takes the bound's type, or the set's
  element type for `∉`, so write `∀ ε > (0 : ℝ)` for a real ε. An
  unconstrained `0` defaults to ℕ.
- **Quantifier binder versus body.** In `∀ x: E …`, if `E` is followed by `:`
  or `,`, then `E` was the binder's type. Otherwise `E` is the body and `x` is untyped.
  For example, `∀ x: x = x` has an untyped `x`.
- **Set builder versus set literal.** Inside `{`, a leading binder followed by `|`
  is a set builder. Anything else is a literal.
- **Instance Π** (since 0.109.0). `[i: C] → β` is Lean's `[i : C] → β`: a
  use leaves `i` to instance search, as a declaration's instance
  parameter. `C` must be a class (`PL3001` otherwise), and the brackets
  bind one name. A class-typed `(i: C) → β` stays explicit, as in Lean.
  `[` starts no other expression: after one, `a[i]` indexes.
- **Finite sets.** `Finset(α)` is the type of finite sets of α. `range(n)` is
  `{0, …, n − 1}` and `card(S)` is the number of elements. Membership, bounded
  binders and `⊆ ∪ ∩ \` work on a `Finset` as on a `Set`, and each keeps its
  operand's type. `{x ∈ S | P}` with S a `Finset` is again a `Finset`
  (Mathlib's `Finset.filter`), and since 0.130.0 `finsetFilter(p, S)` is that
  filter at a predicate `p` that is no λ. `∏ x ∈ S: f(x)` and
  `∑ x ∈ S: f(x)` need S to be a `Finset` (`PL3010` otherwise) and map to
  `Finset.prod` and `Finset.sum`; since 0.132.0 `finsetProd(S, f)` and
  `finsetSum(S, f)` are those at a function `f` that is no λ. Set
  literals `{a, b}` are always `Set`s.
- **Images.** `{f(x) | x ∈ S}` is Mathlib's `Set.image` (or `Finset.image`
  for a `Finset` S). Since 0.89.0 the same constants are also functions,
  `setImage(f, s)` and `finsetImage(f, s)`, for an image of a function
  that is no λ (`setImage(⇑e, s)`, as `import-lean` prints Lean's `⇑e ''
  s`).
- **Other collections.** `∈` and bounded binders also work on a type with
  a `Membership` instance in scope, and on Lean's `Option(α)`, `List(α)`,
  `Array(α)` and (since 0.127.0) `Multiset(α)`, whose global instances Lean
  finds itself. Since 0.130.0 they work on a filter too, whose members are
  sets (`s ∈ f` at `s: Set(α)`, `f: Filter(α)`), and `⊆` works between two
  lists or two multisets, as `∪` and `∩` do since 0.135.0 (at a type with
  decidable equality, which Lean checks). Since 0.151.0 they work on every
  other type of Mathlib's with a `Membership` instance of its own whose
  elements' type is one of its arguments: a partial value (`a ∈ o` at `o:
  Part(α)`), a sequence (`Stream'.Seq`), `Cycle`, `NonemptyInterval`, `Sym`,
  `RelSeries`, `Finmap`, a sphere, and, with sets as members, `Ultrafilter`
  and the filter bases. A first-order `Theory` is a set of sentences, with
  `⊆`, `∪` and `∩` too. Since 0.153.0 they also work where Lean fixes the
  elements' type itself: a `ZFSet`, a `PSet` or a `Class` has members of its
  own type, a `BoxIntegral.Prepartition(I)` or `TaggedPrepartition(I)` has
  boxes, and a `BoxIntegral.Box(ι)` has points `ι → ℝ`. A list's constructors
  are `nil` and
  `cons`, or since 0.127.0 by their qualified names, `List.cons(a,
  List.nil)`. `\` also works on a type with an `SDiff` instance in scope, and
  pointwise on a function type whose codomain has one (Lean's
  `Pi.instSDiff`): `(x \ y)(i) = x(i) \ y(i)`.
- **Subobjects.** Since 0.135.0 `∈` and bounded binders work through
  Mathlib's `SetLike`: on a type with an instance of it in scope (`K: S` with
  `i: SetLike(S, G)`, whose elements are of type `G`), and on an extern of
  one of Mathlib's own such types: `Subsemigroup`, `Submonoid`, `Subgroup`
  and their additive forms, `Subsemiring`, `Subring`, `Ideal`, `Submodule`
  (`m ∈ N` at `m: M`, `N: Submodule(R, M)`), `UpperSet`, `LowerSet`,
  `TopologicalSpace.Opens` and `Closeds`, and `Sym2`; since 0.138.0 also
  `Subalgebra` (`a ∈ S` at `a: A`, `S: Subalgebra(R, A)`),
  `NonUnitalSubalgebra`, `StarSubalgebra`, `IntermediateField`, `Subfield`,
  `NonUnitalSubsemiring`, `NonUnitalSubring`, `TwoSidedIdeal`,
  `SubMulAction` and `Sylow`; since 0.143.0 also `Order.Ideal`,
  `Order.PFilter`, `Order.Cofinal`, `Flag` and
  `SimpleGraph.ConnectedComponent` (`v ∈ C` at a vertex `v`); since 0.145.0
  also `Subspace`, and since 0.146.0 `AffineSubspace` (`p ∈ s` at a point `p: P`,
  `s: AffineSubspace(k, P)`); since 0.148.0 also `SubAddAction`, `Sublattice`,
  `CompleteSublattice`, `BooleanSubalgebra`, `ConvexCone`, `ValuationSubring`,
  `LieSubalgebra`, `LieSubmodule`, `NonUnitalStarSubalgebra`, `OpenSubgroup`,
  `OpenAddSubgroup`, `OpenNormalSubgroup`, `ClosedSubgroup`, and of
  `TopologicalSpace` `Compacts`, `NonemptyCompacts`, `PositiveCompacts`,
  `CompactOpens`, `Clopens` and `IrreducibleCloseds`. Since 0.151.0 they work
  on every such type of Mathlib v4.36.0 whose elements' type is one of its
  arguments (`FractionalIdeal`, `ConvexBody`, `ProperCone`, `Partition`, a
  `Substructure` and the homogeneous ones among them), on the abbreviations
  `LieIdeal` and `PointedCone`, and on the opens of a scheme
  (`AlgebraicGeometry.Scheme.Opens`), read by what its extern unfolds to. An
  extern is known by its Lean name. Lean gives these no `⊆`, `∪`, `∩` or `\`,
  so neither does ProofLang: `H ≤ K` is inclusion.
- **`|`.** In prefix position, `|` opens an absolute value. In infix position it closes
  one or separates a set builder. Since `|` is never a binary operator, the reading
  is unambiguous: `{x ∈ S | |x| > 1}` parses as intended.
- **Dependent types.** `(x: A) → B(x)` is a Π type, and `(x: A) × B(x)` is a Σ
  type. A parenthesised typed binder that is not followed by `→` or `×` is a
  type ascription when it names exactly one identifier. With more names it is
  an error.
- **`let x := v: body`** names a value inside an expression, with an
  optional type (`let x: ℝ := 2: x * x`). It means `body` with `v` in place
  of `x`, and has that semantic hash, so `let` is for readability only.
- **Projections.** For a pair `p: A × B`, `p.1` and `p.2` are its
  components (Lean's `Prod.fst`/`Prod.snd`). `p.1.2` nests.
- **The wildcard `_`.** In a `match` arm, `_` matches anything and binds
  nothing (`node(_, v, _) ↦ v`). A binder named `_` is never in scope, so
  `_` can never be referred to.
- **Braces after an expression** are explicit instances (§5.3), never a set:
  a set is never applied by juxtaposition, so `f{a}` had no other reading.

### 5.3 Explicit instances

An instance argument is normally found by Lean's instance search, and
ProofLang does not write it. `f{i}` states it: `f` at the instance `i`.

```
-- Which of two orders: `x` and `y` both provide `≤` on α.
theorem le_ext(α: Type, x: LE(α), y: LE(α)):
    given:
        h: ∀ a, b ∈ α: le{x}(a, b) ↔ le{y}(a, b)
    prove: x = y

-- An instance search would not build, from an argument `f: ℕ → Max(α)`.
max{f(0)}(a, a) = a
```

- **Which parameters.** The braces fill the instance parameters (`[i: C(α)]`)
  among the callee's leading implicit and instance ones, in order:
  `f{i₁, i₂}` gives the first two. The implicit parameters are still
  inferred. Giving more instances than the callee has is `PL3003`.
- **When an instance is read** (since 0.92.0). As Lean synthesizes an
  instance once its class's inputs are known, a given instance is
  elaborated once its class's first argument is (`D(F, α)`'s `F`), before
  the next argument, and otherwise after the call's arguments. Which side
  fixes an implicit argument both determine can change the term: in
  `Monotone{SubtypePreorder(p)}(f)` the function `f` fixes `α` as
  `SetElem(s)`, as Lean has it, not the instance's `Subtype(p)`. Since
  0.95.0 a class's inputs are exactly its parameters not marked as
  outputs: an `extern class` writes Lean's mark, `α: outParam(Sort(v))`,
  as `import-lean` does (`outParam(T)` reads, and hashes, as `T`). A class
  with no mark (the prelude's, or an `extern class` written without them)
  keeps the first-argument approximation: no mark is no evidence that it
  has no outputs.
- **Applied or not.** `f{i}(a, b)` is the call; `f{i}` alone is the
  function at that instance, which can be passed on (`Monotone(max{i})`).
- **Operators.** An operator has no place for braces: `a ≤{i} b` would read
  `{i}` as a set. The order and lattice operators have names that take one:
  `le{i}(a, b)` is `a ≤ b`, `lt{i}(a, b)` is `a < b`, `max{i}(a, b)` and
  `min{i}(a, b)` (Mathlib's `⊔` and `⊓`) at instance `i` (of `LE(α)`,
  `LT(α)`, `Max(α)`, `Min(α)`). `le` and `lt` take braces only; without
  them, write `a ≤ b`. An arithmetic operator, a numeral or a cast is
  stated with an extern of its Lean constant, as `import-lean` does since
  0.139.0 (it also writes an instance's type, `(SetMul: Mul(Set(α)))`), and
  since 0.141.0 for `|x|`, which has two, a lattice and a group:
  `abs{l, g}(x)`. The product of two sets, by an instance Mathlib only opens in its `Pointwise`
  scope:

  ```
  -- `Mul` an `extern class`, so `i` is an instance parameter:
  extern SetMul({α: Type(u)}, i: Mul(α)) → Mul(Set(α)) = Set.mul

  HMulHMul{instHMul{SetMul}}(s, t)      -- Lean's `s * t`
  OfNatOfNat(1){OneToOfNat1{SetOne}}    -- Lean's `(1 : Set α)`
  ```
- **Lean.** `f{i}(a, b)` is `@f _ i a b`, every argument given by position.
  So the callee's parameters must be Lean's: an `extern` imported from Lean
  or written to match its constant, a ProofLang definition, one of the
  four prelude names above, or since 0.130.0 `atTop`, `nhds`, `Continuous`
  or `ContinuousAt` (`nhds{t}(x)`, at one of two topologies). Another
  prelude function, or a local, is `PL2017`.
- **Many instances of one class** (since 0.134.0), as Mathlib's lattice of
  topologies has them. A parameter `t: ι → TopologicalSpace(α)` is a family
  whose members search cannot choose between, so it is no instance in Lean
  (`{t : …}`), and a member is stated: `Continuous{t(i), u}(f)`. The
  variable of `∀ t ∈ T` and `∃ t ∈ T`, over a set of instances, is an
  instance inside, as that of `∀ t: TopologicalSpace(α)` is.
- **Meaning.** An explicit instance is part of the term: `le{i}(a, b)` and
  `a ≤ b` have different semantic hashes, even where search would find `i`.
  Write it where search finds another instance or none: an instance built
  from the arguments (`Subtype.semilatticeSup(Psup)`), or one of two that
  both provide the operator (`LE.ext`'s `x` and `y`).
- **After a call** (since 0.80.0): `f(a){i}` fills the instance
  parameters that come right after the arguments, in order, as `f{i}`
  fills the leading ones: Lean's `DecidableLE (α) [LE α]` is
  `DecidableLE(α){i}`. The call may go on, `f(a){i}(b)`. Without braces
  those trailing instances are found by search, as before.
- **After a name or a call only.** The grammar reads braces after any
  postfix expression, but only a constant's name (`max`, `A.f`) or a call
  of one takes them: `(f ∘ g){i}` parses and is `PL2017`, and so is an
  operator's call, `max(a, b){i}` (the prelude's `max` takes no braces;
  its form at an instance is `max{i}(a, b)`).
- **Spacing.** `f {i}` is the same as `f{i}`; the canonical printer writes
  no space.
- **Implicit arguments by name** (since 0.82.0): after the instances, the
  braces may give implicit parameters by name, `name := value`, for an
  argument no unification infers. An eliminator's motive is the case:

  ```
  extern EqNdrec({α: Sort(u)}, {a: α}, {motive: α → Sort(v)}, m: motive(a),
      {b: α}, h: a = b) → motive(b) = Eq.ndrec from Init.Prelude

  theorem t(α: Type, C: α → Type, a: α, b: α, h: a = b, x: C(a)):
      EqNdrec{motive := C}(x, h) = EqNdrec{motive := C}(x, h)
  ```

  The parameters before a named one are filled as at any use (an implicit
  inferred, an instance by search, or by the braces' instances, which come
  first: `f{i, motive := m}`). A name that is no implicit or instance
  parameter before the callee's next explicit one, or a name given twice,
  is `PL2017`; an instance after a named argument is a parse error. The
  callee is a constant whose parameters are Lean's, as for instances.
  Unlike a given instance, a named implicit is no part of the meaning: the
  IR has every implicit argument, inferred or given, so the hash is the
  same. In Lean, a constant whose parameter named `motive` heads its
  result type (an eliminator) is written with every argument by position,
  `@Eq.ndrec α a C x b h`, since Lean's elaborator, too, infers no motive
  there.

  One after an explicit argument goes in braces between the groups:
  `LinearEquiv(σ){σ' := σ'}(M, M₂)`, whose `σ'` only an instance relates to
  `σ`. Imports write it so since 0.137.0, and they also name a class's
  implicit that nothing else gives, `AddEquivToIntLinearEquiv{modM := modM,
  modM₂ := modM₂}(e)`. The generated Lean leaves out one that instance
  search finds, `LinearEquiv σ M M₂`, and gives any other that Lean could
  not infer with every argument by position, `@f …`.

### 5.4 A variable with none of its arguments filled in

A variable or hypothesis whose type starts with implicit parameters has them
filled in wherever it is named: `h` of `{n: ℕ} → P(n)` is `P(?n)`. Since 0.152.0
`@h` is `h` itself, and `@h(a, b)` gives its arguments by position, the hidden
ones too:

```
extern RespectsIso(P: {R: Type} → {S: Type} → (f: R → S) → Prop) → Prop = RespectsIso

theorem t(P: {R: Type} → {S: Type} → (f: R → S) → Prop, h: RespectsIso(@P)):
    RespectsIso(@P)

theorem u(Q: {n: ℕ} → {m: ℕ} → Prop, h: @Q(1, 2)): @Q(1, 2)
```

- **Nothing follows.** The arguments may stop anywhere: `@Q(1)` is still a
  function of `m`. No implicit or instance argument is added after them.
- **`_`** in the place of an instance leaves it to search, as a call does.
- **Too many** arguments are `PL3003`.
- **Variables only.** `@` before a constant is `PL2017`: its implicit arguments
  are given by name, `f{x := a}` (§5.3).
- **Meaning.** `@h` is `λ {n: ℕ} ↦ h`, written out, and hashes as it.
- **Lean** has the same notation. `@h` is written there also where ProofLang
  takes an instance as an ordinary argument, and a partial application as
  `@(@Q 1)`, since Lean would add a λ to `(@Q 1)`.

## 6. Proof declarations

```
proof addition_is_commutative:
    strategy automatic

proof theorem_name:
    strategy search(depth = 5, timeout = 30s)

proof addition_is_commutative:
    by:
        intro a b
        exact Nat.add_comm a b
```

The meaning is in `proof_engine.md`. The strategies are:

| Strategy | Arguments |
|---|---|
| `automatic` | none |
| `search` | `depth = <natural>` (default 3), `timeout = <duration>` (default 30s) |
| `induction` | `on = <variable>` (required): a parameter or a leading-`∀` variable |
| `simplify` | `using = [lemma, …]` (optional; without it, the lemma index) |
| `rewrite` | `using = [lemma, …]` (required) |

Any other name is a semantic error (`PL2009`), and so is an invalid
argument (`PL2016`). Neither is a parse error, so new strategies never need
grammar changes. A lemma is a ProofLang declaration (`double_eq`,
`Mod.thm`) or a Lean constant written by its Lean name (`Nat.add_comm`),
which Lean checks. A list `[…]` is valid only as a strategy argument.

### 6.1 Structured proofs

A proof can state intermediate **claims** in ProofLang, each justified on
its own, before closing the goal:

```
proof sq_sum_le:
    have diff: 2 * (a ^ 2 + b ^ 2) - (a + b) ^ 2 = (a - b) ^ 2
    have nonneg: (a - b) ^ 2 ≥ 0
        by: positivity
    strategy automatic
```

- A claim is elaborated and type-checked like any statement. It may use the
  theorem's parameters and the earlier claims, which are hypotheses named
  after the claims.
- A claim without an indented step is proved by `strategy automatic`, and
  so is the goal when there is no closing step.
- Each claim is its own obligation for the planner. A claim whose sequent
  equals an earlier theorem's is resolved by citing that theorem.
- In Lean, each claim becomes `have name : P := by …`. A false claim fails
  the theorem, even if the goal is true.
- Structured proofs are for theorems. An instance law takes a single step.

Since 0.25.0, steps may also work on the **goal**. Each later step, and the
closing one, sees the context and the goal the earlier steps leave:

```
proof add_converges:
    intro ε, hε                                   -- the goal's ∀ ε, ε > 0 →
    obtain N₁ ∈ ℕ, h₁: ∀ n ∈ ℕ: n ≥ N₁ → |u(n) - a| < ε / 2
    use N₁                                        -- the goal's ∃ N
    intro n, hn
    strategy automatic
```

- **`intro x, h, …`** names the goal's leading `∀` variables and `→`
  premises in order, looking through definitions (`ConvergesTo(u, a)` is
  its `∀ ε`). A bounded `∀ x ∈ S` gives `x`, then `x ∈ S`. Lean: `intro x
  h`.
- **`obtain x ∈ T, h: P`** is the claim `∃ x ∈ T: P`, proved by its
  indented step or `strategy automatic`; then the witness `x` and the fact
  `h` join the context. Lean: `obtain ⟨x, h⟩ : ∃ x : T, P := by …`.
  - Since 0.28.0 the fact may come in parts, `obtain x ∈ T, h₁: P₁, h₂:
    P₂`. The claim is `∃ x ∈ T: P₁ ∧ P₂` (nested to the right, as `∧`
    parses), and each part joins the context under its own name. A part
    ends at a top-level `,`, does not see the names of the parts before
    it, and a last part that is an `∧` itself stays whole. Lean: `obtain
    ⟨x, h₁, h₂⟩ : …`. Natively: `Exists.elim`, then `And.left` and
    `And.right`.
- **`use e`** answers a goal `∃ x: P` (an unbounded `∃`) with the witness
  `e`; the goal becomes `P` of it. Lean: `refine ⟨e, ?_⟩`.
- The words are soft keywords, at the start of a proof line only.
- `strategy automatic` also applies a hypothesis whose conclusion matches
  the goal (`hu (ε / 2)`, its premise `ε / 2 > 0` proved too). In Lean
  that is one `apply_assumption only [h]` alternative per hypothesis.

Since 0.26.0, also proof by contradiction and proofs in two branches:

```
proof limit_unique:
    suppose hab                                   -- hab: ¬(a = b); goal False
    …

proof square_nonneg:
    cases h: x ≥ 0 ∨ x < 0
        left:                                     -- h: x ≥ 0
            strategy automatic
        right:                                    -- h: x < 0
            strategy automatic

proof abs_bounds:
    split                                         -- the goal -e < x ∧ x < e
        left:
            strategy search
        right:
            strategy search
```

- **`suppose h`** adds `h: ¬G` (`G` the goal); the goal becomes `False`.
  Lean: `by_contra h`.
- **`cases h: P ∨ Q`** is a closing step. The disjunction is proved by
  `strategy automatic` (a claim before it can provide it), then the
  `left:` block proves the goal with `h: P`, and the `right:` block with
  `h: Q`. Each block is a structured proof of its own. Lean: `obtain h | h :
  P ∨ Q := by …`, then a bullet per case.
- **`split`** is a closing step on a goal `A ∧ B` (blocks for `A` and `B`)
  or `A ↔ B` (blocks for `A → B` and `B → A`). Lean: `refine ⟨?_, ?_⟩` or
  `constructor`.

Since 0.30.0, `use` also answers a goal `a ∣ b`, with the `c` of `b = a ·
c`. A claim may be proved by structured steps of its own, indented under
it (`use`, `obtain`, …, then a closing step).

Since 0.31.0, also proof by induction on a natural number:

```
proof gauss:
    induction n
        zero:                                     -- the goal at n = 0
            strategy automatic
        succ k, ih:                               -- ih: the goal at k
            have step: sum(k + 1) = sum(k) + (k + 1)
            strategy automatic                    -- the goal at k + 1
```

- **`induction n`** is a closing step on a variable `n` of ℕ in context.
  The `zero:` block proves the goal at `0`. The `succ k, ih:` block proves
  it at `k + 1`, with `k: ℕ` and `ih`, the goal at `k`, in context. Each
  block is a structured proof of its own. Lean: `induction n with | zero
  => … | succ k ih => …`. Natively: `Nat.rec`.
- **No hypothesis may mention `n`**, as Lean would move it into the goal
  and change both cases: state it in the goal (`P → Q`) instead.
- **Strong induction** (since 0.32.0): `induction n strong, ih:`, then
  one block that proves the goal with `ih: ∀ k ∈ ℕ: k < n → G(k)` in
  context. `n` stays nameable. A hypothesis that mentions `n` is
  generalized, as Lean's `induction` does: it stays in context, and `ih`
  asks it of each `k` (`given: m ≥ 2` gives `ih: ∀ k: k < m → k ≥ 2 →
  …`). Lean: `induction n using Nat.strongRecOn with | ind n ih => …`.
  Natively: `Nat.strongRecOn`.
- **Structural induction** (since 0.34.0): `induction t` on a variable of
  a project inductive type without parameters or indices, then one block
  per constructor in order: `leaf:`, `node(l, r), ihl, ihr:` (the field
  names, then an induction hypothesis per recursive field). Each proves
  the goal at the constructor applied to its fields. Lean: `induction t
  with | leaf => … | node l r ihl ihr => …`. Natively: `T.rec`.
- **Case analysis on a number's shape** (since 0.33.0): `cases n:`, then
  the blocks `0:`, `1:`, …, `c − 1:` in order and `k + c:`. Each proves
  the goal with `n` replaced. The hypotheses that mention `n` come again
  at the shape, under their names, and `n` is not nameable in the blocks.
  A goal that casts `n` is refused. Lean: `revert` the hypotheses, `match
  n with | 0 => … | k + c => …`, then `intro` them. Natively: `Nat.rec`
  nested `c` deep.
- **Casts of `n` go to the leaves** in the `succ` case: `↑n` becomes `↑k
  + 1`, as the elaborator writes casts everywhere else, so that `ih`'s
  `↑k` and the goal's are the same term. Lean's goal is rewritten by
  `simp only [Nat.cast_succ]` first, which moves exactly those casts.

### 6.2 Calculations

A `calc:` step proves a relation by a chain of links, each justified on
its own, as written on paper:

```
theorem sq_bound(a, b ∈ ℝ, h: a ≤ b, ha: 0 ≤ a): a ^ 2 ≤ b ^ 2
proof sq_bound:
    calc:
        a ^ 2
        = a * a
        ≤ a * b
            by: exact mul_le_mul_of_nonneg_left h ha
        ≤ b * b
            strategy automatic
        = b ^ 2
```

- **Shape.** The first line is a term. Each further line is a relation
  (`= < ≤ > ≥ ⊆ ∣ ↔`) and the next term. A link without an indented step
  is proved by `strategy automatic`.
- **Typing.** All terms are elaborated together, each expected to have the
  previous term's type. So in a real calculation the numerals are reals,
  not naturals.
- **What it proves.** The chain composes like the relations do:
  - `=` keeps the other relation.
  - `<` with `≤`, in either order, gives `<`, and `>` with `≥` gives `>`.
  - `⊆`, `∣` and `↔` compose only with themselves. `⊆` between multisets
    does not (Mathlib has no `Trans` instance for it).

  Any other mix (`<` with `>`, `≤` with `⊆`) is `PL2017`. The composed
  relation, from the first term to the last, must be exactly the goal
  (`PL3001` otherwise): start at its left side and end at its right side.
- **In proofs.** A calculation can be a whole proof, the closing step after
  claims (§6.1), or a claim's justification. Each link is an obligation of
  its own, so direct resolution and every strategy apply per link.
- **In Lean.** It becomes a Lean `calc`, the first link written out and the
  rest as `_ op term`, each `:= by` its own plan.

## 7. Structures and instances

```
structure Monoid:
    carrier: Type
    op: carrier → carrier → carrier
    unit: carrier
    laws:
        associative(op)
        left_unit: ∀ a ∈ carrier: op(unit, a) = a

instance NatAddMonoid: Monoid:
    carrier := ℕ
    op := λ a, b ↦ a + b
    unit := 0
    laws:
        associative: strategy automatic
        left_unit: by: intro a; simp
```

Declaring a structure establishes **nothing** about any carrier. Laws are
fields of proposition type, so every instance must discharge each one as an
explicit proof obligation (brief §5.4).

## 8. Diagnostics codes

| Range | Phase |
|---|---|
| `PL1000–PL1099` | lexing |
| `PL1100–PL1999` | parsing |
| `PL2xxx` | semantic analysis (names, modules, scopes) |
| `PL3xxx` | type checking |
| `PL4xxx` | proof generation |
| `PL5xxx` | Lean compilation (mapped back from Lean messages) |
| `PL6xxx` | kernel verification and axiom audit |

The authoritative list of codes is `lib/src/diagnostics/diagnostic_codes.dart`.

## 9. Meaning (informative summary)

- Two sources that differ only in operator spelling, layout, theorem
  parameters versus leading `∀`, or bound-variable names have the **same
  semantic identity**.
- A membership binder over a type (`x ∈ ℝ`) means `x : ℝ`. A membership binder
  over a set (`x ∈ S`) means `x : α` together with a hypothesis `x ∈ S`.

## 10. Syntax evolution

- `prooflang.toml` declares `edition = 1`. New hard keywords, and any change to
  the meaning of existing syntax, may appear only in a new edition. Older
  editions keep parsing under their own rules.
- New soft keywords and new strategy names may be added within an edition,
  because they cannot break existing sources.
- Behaviour that is an error today, such as chained relations, may become valid in
  a later edition. Valid syntax never becomes an error within an edition.
