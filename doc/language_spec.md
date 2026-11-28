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
identifiers elsewhere): `given prove strategy laws extends extern from`.
`extern` starts a declaration only at the start of a top-level line followed
by a name. It was added within edition 1, which §10 allows for soft keywords
only. `prod` and `sum` (the ASCII spellings of `∏` and `∑`, §5.2) are soft
in the same way. They start a big operator only when followed by a name and
`∈`, so `sum(a, b)` remains an ordinary call. Keeping these soft
avoids taking common mathematical names away from authors.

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
| mapsTo | `↦` | `=>` |
| bigProd | `∏` | `prod` (soft, §3.3) |
| bigSum | `∑` | `sum` (soft, §3.3) |

ASCII-only operators: `= < > + - * / % ^ \ :=` and punctuation
`( ) [ ] { } , : . |`.

`×` deliberately has no symbolic ASCII alias: `*` would be ambiguous between
multiplication and product types, and the parser does not know which
expressions are types.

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
declaration ::= definition | theorem | proof | structure | instance | law | axiom | extern

extern     ::= 'extern' IDENT params? '→' expr⁶¹ '=' qualifiedName ('from' qualifiedName)? NEWLINE
               -- expr⁶¹: parsed above the relations, so '=' ends the type

definition ::= 'definition' IDENT params? ('→' expr)? ':' body
theorem    ::= 'theorem'    IDENT params? ':' (body | givenProve)
axiom      ::= 'axiom'      IDENT params? ':' body
law        ::= 'law'        IDENT params? ':' body
proof      ::= 'proof'      IDENT ':' proofBody
structure  ::= 'structure'  IDENT params? ('extends' expr (',' expr)*)? ':'
               NEWLINE INDENT structureMember+ DEDENT
instance   ::= 'instance'   IDENT ':' expr ':'
               NEWLINE INDENT instanceMember+ DEDENT

params     ::= '(' (binder (',' binder)*)? ')'
body       ::= expr NEWLINE                       -- inline
             | NEWLINE INDENT expr NEWLINE DEDENT -- block

givenProve ::= NEWLINE INDENT
                 'given' ':' NEWLINE INDENT givenItem+ DEDENT
                 'prove' ':' body
               DEDENT
givenItem  ::= binder NEWLINE | expr NEWLINE

proofBody  ::= proofStep NEWLINE | NEWLINE INDENT proofStep NEWLINE DEDENT
proofStep  ::= 'strategy' IDENT ('(' (namedArg (',' namedArg)*)? ')')?
             | 'by' ':' RAW_TACTIC
namedArg   ::= IDENT '=' expr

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
  - The identity of an extern is the Lean constant, not its ProofLang name.
  - A function-typed result needs parentheses: `→ (ℕ → ℕ)`.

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

## 5. Expressions

### 5.1 Precedence and associativity

From loosest to tightest. The numbers are the binding powers used by the
Pratt parser (`lib/src/syntax/precedence.dart`).

| Power | Operators | Associativity |
|---|---|---|
| 0 | `∀ … :`, `∃ … :`, `∏ … :`, `∑ … :`, `λ … ↦`, `if … then … else`, `match` | prefix; the body extends as far right as possible |
| 10 | `↔` | non-associative |
| 20 | `→` | right |
| 30 | `∨` | right |
| 40 | `∧` | right |
| 50 | `¬` | prefix |
| 60 | `= ≠ < ≤ > ≥ ∈ ∉ ⊆ ∣` | non-associative |
| 65 | `×` | right |
| 70 | `∪` | left |
| 75 | `∩ \` | left |
| 80 | `+ -` | left |
| 90 | `* / %` | left |
| 95 | unary `-` | prefix |
| 100 | `^` | right |
| 105 | `∘` | right |
| 110 | call `f(x)`, index `a[i]`, field `a.x` | postfix |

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

### 5.2 Grammar

```
expr     ::= prefixForm | binary
prefixForm ::= quantifier | bigOperator | lambda | ifExpr | matchExpr
quantifier ::= ('∀' | '∃' | '∃!') binder (',' binder)* ':' (expr | NEWLINE INDENT expr NEWLINE DEDENT)
bigOperator ::= ('∏' | '∑') IDENT '∈' expr ':' (expr | NEWLINE INDENT expr NEWLINE DEDENT)
lambda   ::= 'λ' binder (',' binder)* '↦' expr
ifExpr   ::= 'if' expr 'then' expr 'else' expr
matchExpr::= 'match' expr (',' expr)* ':' NEWLINE INDENT (expr '↦' expr NEWLINE)+ DEDENT

postfix  ::= atom ( '(' args? ')' | '[' expr ']' | '.' IDENT )*
args     ::= expr (',' expr)*
atom     ::= IDENT | NAT | DECIMAL | STRING | DURATION | 'true' | 'false'
           | '(' expr ')'                         -- grouping
           | '(' expr (',' expr)+ ')'             -- tuple
           | '(' expr ':' expr ')'                -- type ascription
           | '(' IDENT (',' IDENT)* ':' expr ')' ('→' | '×') expr  -- dependent Π / Σ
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
- **Finite sets.** `Finset(α)` is the type of finite sets of α. `range(n)` is
  `{0, …, n − 1}` and `card(S)` is the number of elements. Membership, bounded
  binders and `⊆ ∪ ∩ \` work on a `Finset` as on a `Set`, and each keeps its
  operand's type. `{x ∈ S | P}` with S a `Finset` is again a `Finset`
  (Mathlib's `Finset.filter`). `∏ x ∈ S: f(x)` and `∑ x ∈ S: f(x)` need S to
  be a `Finset` (`PL3010` otherwise) and map to `Finset.prod` and
  `Finset.sum`. Set literals `{a, b}` are always `Set`s.
- **`|`.** In prefix position, `|` opens an absolute value. In infix position it closes
  one or separates a set builder. Since `|` is never a binary operator, the reading
  is unambiguous: `{x ∈ S | |x| > 1}` parses as intended.
- **Dependent types.** `(x: A) → B(x)` is a Π type, and `(x: A) × B(x)` is a Σ
  type. A parenthesised typed binder that is not followed by `→` or `×` is a
  type ascription when it names exactly one identifier. With more names it is
  an error.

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

The meaning is in `proof_engine.md`. In edition 1 the strategies are
`automatic` and `search`; any other name is a semantic error (`PL2xxx`), not a
parse error, so new strategies never need grammar changes.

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
