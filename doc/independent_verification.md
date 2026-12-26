# Independent verification

Since 0.6.0, ProofLang can verify proofs **without Lean**. A build that has
Lean (`prooflang build --certify`) exports a *certificate*: every verified
theorem's proof term, with everything it depends on down to Lean's `Init`.
`prooflang verify --offline` then re-checks it with **ProofLang's own
kernel**, written in Dart (`lib/src/kernel/`). No Lean, Lake or Mathlib is
needed on that machine. CI runs it on a runner with no Lean installed.

```
prooflang build --certify      # with Lean: verify, and write generated/certificate/
prooflang verify --offline     # anywhere: ProofLang's kernel, no Lean
prooflang check-certificate generated/certificate/certificate.plcert
```

Producing *new* proofs still needs Lean. Proof search, tactics and the
elaboration of the generated source all run there. Stage 2 of the plan,
below, moves those into ProofLang.

## What is checked, and what is trusted

The certificate's producer is **not trusted**. A certificate and manifest
written by hand get nothing verified that Lean would not verify. What
offline verification does trust, explicitly:
- **ProofLang's kernel:** about 3,900 lines of Dart in a layer that imports
  nothing else.
- **The statement converter,** for `link: hash` records.
- **Two pin files.** Both are generated reproducibly from the pinned Lean
  and Mathlib, and committed for review:
  - the kernel pins (`lib/src/kernel/kernel_pins_data.dart`);
  - the library pins (`lib/src/kernel/pins/mathlib-v4.36.0.pins.gz`).

An obligation is verified offline iff:

1. **The certificate is for this source.** The manifest records the
   SHA-256 of each generated Lean module.
   - `verify --offline` regenerates the Lean from the sources (no Lean
     needed), with the search scripts the certified build replayed (shipped
     in the certificate), and requires the same text and obligation id.
   - The header comment is not hashed. It holds a working-directory path,
     so ignoring it lets a certificate be verified from anywhere.
2. **The kernel accepts the whole certificate,** down to `Init`. That
   covers Mathlib's definitions, inductive types and recursors, not only
   the project's theorems. A declaration the certificate does not contain
   cannot be referred to.
3. **The kernel's own extensions are Lean's.** The kernel treats some
   declarations specially: `Nat` and its literal arithmetic (`Nat.add`,
   `Nat.ble`, …), `Bool`, `String`, `Eq`, the quotients, and the axioms
   `propext`, `Classical.choice` and `Quot.sound`. These, and everything
   their meaning depends on (254 declarations), are **kernel-pinned**: a
   certificate declaring any of those names with different content is
   rejected.
   - Without this, a certificate could define `Nat.add a b := a` and still
     get `2 + 3 = 5` by computation, which proves `False`.
   - It could also declare `propext : False` and pass the axiom audit.
4. **The axioms are allowed.** The theorem depends only on the
   kernel-pinned standard axioms, plus the project's declared `axiom`s.
   Each of those must state exactly the ProofLang axiom (converted back,
   same semantic hash). `sorryAx` fails it.
5. **The statement means the ProofLang theorem** (`link: hash`):
   - Converted back to ProofLang by the importer (`LeanToIr`, as
     `import-lean` does), it has the theorem's semantic hash. Lean has one
     term for `s ⊆ t` and `s ≤ t` between sets or finite sets (as for `∪`
     and `max`, `∩` and `min`), so the theorem's hash with `⊆`, `∪` and `∩`
     in place of the other spelling counts too (since 0.131.0). Not where
     a binder's instance may be the one `≤` means (`o: LE(Set(ℕ))`): a
     certificate about `⊆` would then pass for a theorem about that order.
     Universe levels the source states (`Small.{w, v}(α)`, since 0.142.0) are
     compared: a certificate at other levels proves something else. Where
     the source states none, the level Lean chose is not compared, as for
     every constant before 0.142.0.
   - Every declaration its meaning depends on is genuine. The meaning
     closure is every non-theorem reachable through types, definition
     bodies, constructors and recursors; a proof can never change a
     meaning, so theorems are left out.
     - A **library** declaration must match its **library pin**. A
       mismatch means the certificate redefined Mathlib (for example
       `Nat.Prime := True`), and fails the theorem outright.
     - A **project** definition or axiom must mean the ProofLang one:
       - **converted back**, it has the ProofLang declaration's hash;
       - or it is exactly ProofLang's **native compilation** (equal
         digests), as `build --native` makes it. Inductive types link this
         way too, with their constructors; a recursor links with its type,
         since the kernel generated it from the checked type;
       - or, since 0.11.0, it is **proved** equal to the native
         compilation at every argument. This is how Lean's compilation of
         a recursive definition (`brecOn`, matchers) links. The proof is
         built from the native compilation's shape: `T.rec`, each case the
         native case body applied by `congr` to the induction hypotheses,
         Lean's step being definitionally the native one. The kernel checks
         it, and the meaning closure then follows the native value instead
         of Lean's auxiliaries. Since 0.48.0 the motive also generalizes an
         indexed family's indices; since 0.49.0 a reflexive field's case
         (`lim(f)`) applies `funext` to its hypothesis `∀ n, theirs (f n)
         = native (f n)`. Lean-made certificates carry `congr` and
         `funext` for these proofs (since 0.49.0);
       - since 0.12.0, a **structure** is exactly its native compilation
         (equal digests): the type, the constructor `S.mk`, and the
         projections `S.f := λ params self, self.i`. Its constructor and
         projections link with it, and the importer converts projection
         functions back to field accesses, so definitions over a structure
         convert back. A **law** links as the definition `λ params,
         statement`, proved equal to Lean's (definitionally).
     - An **instance law**'s theorem (`NatAddMonoid.associative`, the law at
       the instance's fields) links like a theorem: it converts back to the
       obligation's statement, by hash (since 0.12.0).
6. **Otherwise the obligation fails.** When something cannot be linked,
   the record says what and why, with `link: source`: a structure with
   parents or dependent fields, a class, a definition by `match` on a
   nested inductive type (or otherwise outside the native
   fragment), or a library
   declaration outside the pins. It would hold if Lean elaborated
   the generated source. `--trust-elaboration` accepts it as such, and the
   record keeps `link: source`. A statement that converts to a
   *different* meaning always fails.

Measured:

| Project | Offline, strict | With `--trust-elaboration` | What is not linked |
|---|---|---|---|
| Euler example | 18/18 | 18/18 | nothing |
| Inequalities example (since 0.22.0) | 26/26 | 26/26 | nothing |
| Limits example (since 0.23.0) | 6/6 | 6/6 | nothing |
| Euclid example | **12/12** (10/12 before 0.11.0) | 12/12 | nothing: the recursive `factorial` links by proof |
| 20-module benchmark | **23/23** (18/23 before 0.11.0, 19/23 in 0.11.0) | 23/23 | nothing |
| Families example (since 0.48.0) | 15/15 (10/10 before 0.54.0) | 15/15 | nothing: `length`, `total` and `allBelow` on vectors link by proof, and `head` (a match at the index `n + 1`) by the index equation |
| Branching example (since 0.49.0) | 10/10 | 10/10 | nothing: definitions on a reflexive type link by proof |
| Forests example (since 0.53.0) | 16/16 | 16/16 | nothing: each mutual group links by proof, all its members at once, by the block recursor |
| Roses example (since 0.56.0) | 10/10 | 10/10 | nothing: each pair over a nested type links by proof, a motive per nested occurrence |
| Lists example (since 0.59.0) | 15/15 (11/11 before 0.62.0) | 15/15 | nothing: definitions by `match` on a `List` link by proof, each pair over `Rose(ℕ)` and `List(Rose(ℕ))` by the block recursor at `ℕ`, the pair generic in `α` at every `α`, and a match that does not recurse by cases |

Every example project now verifies strictly, so CI runs no
`--trust-elaboration`. Since 0.48.0 a theorem's implicit binders (`{n ∈
ℕ}`, `{h: n > 0}`) stay implicit when its statement converts back, so it
links by hash. What remains unlinkable in general: structures with
parents or dependent fields, classes and their instances as values, and
definitions on nested inductive types, and those on mutual ones outside
the shape the native compiler takes (the others link since 0.53.0).

## Library pins

`lib/src/kernel/pins/mathlib-v4.36.0.pins.gz` holds the content digest
(`kernel_digest.dart`) of every non-theorem declaration in the environment
of the standard library's Lean modules: 141,127 declarations, 3.5 MB. A
digest is content-based: binder names are ignored, while binder infos,
universe parameters, values and every inductive datum are included.
Regenerate it on a toolchain bump, with Lean and the pinned Mathlib:

```
dart run tool/prelude_roots.dart --imports > /tmp/std_imports.txt
cd <mathlib workspace>
lake env lean --run <prooflang>/lib/src/kernel/ProofLangCertify.lean --pins \
    /tmp/library.plcert $(cat /tmp/std_imports.txt) --
dart run tool/pin_library.dart /tmp/library.plcert \
    lib/src/kernel/pins/mathlib-v4.36.0.pins.gz
```

The kernel pins come from `tool/pin_kernel.dart`, run on a certificate of
the foundation roots listed in that tool.

## The certificate (`PLCERT 1`)

`lib/src/kernel/ProofLangCertify.lean` writes it, and its header documents
the format. In short:
- **Hash-consed.** Names, universe levels and expressions are numbered and
  written once.
- **One record per line,** each after everything it refers to.
- **Grouped.** An inductive block is written as its types, then its
  constructors, then its recursors.
- **Quotients together.** The four quotient constants are always written
  together, as Lean's kernel adds them.
- **Roots.** The verified theorems, and (since 0.49.0) `congr` and
  `funext`, which the proofs linking Lean's compilations of definitions
  to the native ones use (`certificate_export.dart`'s `linkingRoots`):
  before, a certificate had them only when Lean's own proofs did.

Measured sizes, with Lean 4.36 and Mathlib v4.36:

| Project | Declarations | Size | Kernel check |
|---|---|---|---|
| Euclid example | 3,331 | 5 MB | 0.8 s |
| Euler example | 9,263 | 15 MB | 2 s |
| 20-module benchmark | 11,010 | 19 MB | 29 s |

## The kernel

`lib/src/kernel/` follows the design of Lean 4's kernel.

- **Terms.** Lean's core calculus: sorts with universe levels, constants,
  application, λ, Π, `let`, literals and projections. Terms are locally
  nameless, and equality is α-equivalence.
- **Levels.** Equivalence and `≥` are decided by case analysis on the
  parameters that decide an `imax`, with each case normalised exactly.
- **Reduction.**
  - β, ζ and δ reduction, with lazy δ by definitional height.
  - ι reduction, with the K rule and structure η.
  - Quotient reduction.
  - Lean's literal arithmetic on `Nat` (`Nat.add`, `Nat.mul`, `Nat.ble`, …,
    computed on big integers).
- **Definitional equality.** Proof irrelevance, η, structure η and
  unit-like types.
- **Declarations.**
  - Axioms, definitions, theorems and opaques: the type is a type, and the
    value has it.
  - Quotients: exactly Lean's built-in signatures.
  - Inductive blocks: shared parameters, strict positivity, universe
    constraints and constructor results. Recursors are *generated* by the
    kernel, and a certificate's recursor is accepted only if identical.
  - Nested inductives (`Lean.Syntax`, through `Array`) are eliminated into
    auxiliary types and translated back, as Lean does.
- **Fuel.** Every reduction step costs fuel, and exhausting it is a
  rejection. So is a stack overflow on a pathological term.
- **Strict input.** Every number in a certificate is unsigned decimal, so
  a negative literal or projection index is rejected. Recursive and
  reflexive flags are computed, never taken from the certificate.
- **Conservative where unsupported.** String-literal expansion is not
  supported, so it can only cause a rejection, never an acceptance.

**Testing.**
- **Acceptance.** The kernel must accept what Lean accepted: the
  benchmark, both examples, and an `Init` fixture with a nested inductive.
- **Rejection.** It must reject every mutation tried:
  - a theorem given another theorem's proof, or a different statement;
  - swapped recursor rules;
  - a missing declaration;
  - an unsafe declaration;
  - a non-positive constructor;
  - a field in too large a universe;
  - large elimination from a two-constructor `Prop`;
  - `2 + 2 = 5` by `rfl`;
  - a tampered project certificate.

## Building without Lean (`build --native`, since 0.7.0)

```
prooflang build --native       # no Lean anywhere: prove, certify, verify
```

ProofLang proves what it can itself, then writes a certificate into
`generated/certificate-native/`, apart from the Lean-made one, which a
native build never replaces. It uses the same format, and is checked by
the same rules as `verify --offline`. The native prover is **not
trusted**: everything it produces goes through the kernel,
statement linking and pins like any certificate.

- **The library: `lib/src/native/init_snapshot.plcert`.** A certificate of
  the 2683 `Init` declarations native proofs use, *proofs included*:
  `Nat` and `Int` and their instances, `Decidable`, `Nat.rec`, order
  lemmas, and the linear-arithmetic and ring reflection (`grind`'s ring
  engine for ℤ). It is exported from Lean by `tool/native_snapshot.dart`,
  whose root list is the record of what native proofs may use. It is
  re-checked by the kernel on every native build (0.7 s), so nothing in
  it is trusted.
- **Mathlib: `lib/src/native/mathlib_snapshot.plcert.gz`** (since 0.16.0
  for ℝ, as `real_snapshot`; with sets and `sqrt` since 0.18.0). The same
  roots plus:
  - Mathlib's `Real`, `Set` and `Real.sqrt`, with the instances Lean
    elaborates their terms with;
  - the `Set` lemmas `by:` blocks cite (`Set.Subset.trans`,
    `Set.union_comm`, …). They take no instance arguments, so the tactics
    apply them by unification;
  - the facts of `lib/src/native/NativeReal.lean`: Mathlib lemmas
    (`sq_nonneg`, `mul_nonneg`, `le_trans`, …) that Lean instantiates at ℝ
    once, filling in their class arguments by instance search. That way
    the native prover applies them by first-order matching, with no
    instance search of its own.

  11035 declarations, re-checked on every native build of a project that
  mentions ℝ or sets (3.8 s); other projects use the `Init` snapshot. The
  facts are theorems, so they add no meaning: `Real`, `Set` and their
  instances are checked against the pins like any library constant.
- **Elaboration** (`native_elaborator.dart`): ProofLang IR to kernel terms,
  for natural numbers with `+ - * / % ^`, integers with `+ - * ^` and
  negation, real numbers (with the Mathlib snapshot) with `+ - * /`, `^` by a
  natural number and negation, the relations `= ≠ < ≤ > ≥`, `∧ ∨ ¬ → ↔`,
  `Prop` variables, `∀` and `∃`, and the project's own definitions and
  inductive types. Each is written with the instances Lean elaborates it
  with (for ℝ, Mathlib's: `Real.instAdd`, `Real.instLE`, numerals through
  `instOfNatAtLeastTwo`, …).
  - Plain definitions translate directly.
  - Structural recursion on ℕ (`match n: 0 ↦ …, k + 1 ↦ …`) compiles to
    `Nat.rec`.
  - **Inductive types** (since 0.9.0) compile to kernel inductive types.
    The kernel checks them (positivity, universes) and generates their
    recursors. Since 0.15.0 these are covered too:
    - **indexed families** (`Vec(α) → ℕ → Type`), whose constructors give
      their result type;
    - **mutual** groups, compiled and checked together as one block, as
      Lean's `mutual … end`;
    - **nested** types (`node(children: List(Rose))`), which the kernel
      eliminates into auxiliary types as Lean does.
  - Structural recursion on a value of a parameterised, non-mutual type
    (`match t:`, one arm per constructor) compiles to its recursor. A
    recursive call on a recursive field becomes that field's induction
    hypothesis. In a recursive match, an arm that reads the matched value
    itself is refused (inside the recursor it would read the top-level
    value).
    - Since 0.48.0, on an **indexed family** too (`length(v: Vec(α, n))`):
      the motive generalizes the indices, which must be distinct
      parameters that nothing else depends on, so the result type must
      not depend on them. A constructor's implicit fields are bound by the
      case though the arm does not name them.
    - Since 0.49.0, on a **reflexive** type (`lim(f: ℕ → Ord)`): a
      recursive call through a function field (`double(f(n))`) is its
      hypothesis applied (`ih n`).
    - Since 0.54.0, on an indexed family at an **index of its own**
      (`head(v: Vec(ℕ, n + 1))`, one ℕ index, no recursive call): the
      index equation carried through the cases, an impossible constructor
      closed by `Nat.noConfusion`. Offline, Lean's matcher is proved equal
      to it by the same equation.
    - Since 0.53.0, a `mutual definition` group: the members that call
      each other, one `f(x: T) → R: match x:` per type of a mutual block,
      compile to the block recursor (one motive per type), a call on a
      field being that field's hypothesis. A mutual induction is the block
      recursor into `Prop`, the group's statements its motives; it proves
      the whole group at once, citing none of it.
    - Since 0.56.0, on a **nested** type (`Rose` in `Seq(Rose)`): a
      `mutual definition` group with one function per motive of the
      recursor, a nested occurrence's (`sizes(ks: Seq(Rose))`) by its own
      recursor (`Rose.rec_1`). Mutual induction, mutual `by:` blocks and
      `cases` take the same motives.
    - A statement with an argument left to inference was left to Lean
      until 0.54.0; since then a written-out vector's implicit lengths and
      element type are inferred before Lean. A hole that remains (an
      argument nothing determines) still leaves the statement to Lean.
  - **Structures and classes** link by digest as Lean declares them: the
    type, `S.mk`, and one projection per field. A parent (`Ext extends
    Base`) is the subobject field `toBase`, and an inherited field access
    `Base.x (Ext.toBase e)` converts back to `e.x`, as ProofLang flattens
    it. A class's projections take `self` as an instance argument.
  - `=` and `≠` take their type from the kernel, which infers the left
    side's type under the binders in scope. So equations between trees,
    or between propositions, are typed correctly.
  - Compilation is deterministic, so `verify --offline` links a native
    definition or inductive type by compiling the ProofLang one again and
    comparing digests. A type's constructors are linked with it. Its
    recursor is linked too, since the kernel generates it from the
    checked type. That covers the recursive definitions and types the
    importer cannot convert back.
- **Proving** (`native_prover.dart`) produces proof terms:
  - an assumption, or a component of one;
  - `rfl` by kernel computation, and `≤` reflexivity;
  - `decide` for closed decidable goals;
  - **linear arithmetic over ℕ**, by reflection through Init's
    `Nat.Internal.Linear` (the engine of Lean's `simp_arith`), with the
    project's definitions unfolded and everything non-linear as atoms;
  - **linear arithmetic over ℤ** (since 0.11.0), by reflection through
    Init's `Int.Internal.Linear`, the engine of Lean's `grind`, which
    *refutes*: `a ≤ b` holds when `b + 1 ≤ a` normalises to `p ≤ 0` with p
    a positive constant (`norm_le`, then `le_unsat`, then `Int.not_lt`).
    Hypotheses combine as over ℕ, scaled by repeated addition, and closed
    goals are decided. Integers elaborate with `- ` and negation, at Lean's
    instances, wherever the left operand's inferred type is ℤ;
  - **ring identities over ℕ** (since 0.8.0), by reflection through
    Init's `Nat.Internal.SOM` (sums of monomials). Powers with a literal
    exponent are expanded as `Nat.pow` computes;
  - **linear combinations of hypotheses** (since 0.8.0), each checked by
    one of the two above:
    - an equation from an equation hypothesis, scaled, then cancelled;
    - an inequality from one or two scaled order hypotheses, with
      equations used in both directions;
    - `=` also from `≤` both ways;
    - since 0.9.0, an inequality between **polynomials**. Each side is
      normalised to a sum of monomials, proved by ring normalisation, and
      the monomials are the atoms of the combination. Example:
      `(k+5)^2 ≤ 2·pow2(k+4)` from `(k+4)^2 ≤ pow2(k+4)`.

    The search picks coefficients from 1 to 3; it is untrusted like the
    rest, and its result is kernel-checked;
  - `∧`, `∨`, and `∃` with small witnesses;
  - since 0.13.0, **substitution**: an equation hypothesis `x = P` is
    rewritten into the goal (`Eq.mpr (congrArg …)`), then ring
    normalisation, which linear combinations cannot do across products;
  - since 0.13.0, **divisibility** over ℕ: `a ∣ b` is `∃ c, b = a * c`.
    The witness is found by polynomial division (`b / a`), or from a
    divisibility hypothesis `a ∣ b'` eliminated to `b' = a * k`
    (`k + (b − b') / a`, or `k · (b / b')`), and its equation is closed by
    any closer. So `2 ∣ n(n+1)` holds by induction, and `a ∣ b → a ∣ b·c`
    by substitution;
  - since 0.14.0, **case analysis on a remainder**, for `d ∣ e(n)` with d
    a small numeral: `n = n % d + d·(n / d)` (`Nat.mod_add_div`, `n % d <
    d`), with one case per remainder by nested `Nat.rec`, the impossible
    one refuted. Each case, such as `6 ∣ (6q+1)(6q+2)(6q+3)`, is a
    polynomial divisibility;
  - since 0.14.0, **`Init` lemmas** applied by first-order matching
    (`Nat.le_of_dvd`, `Nat.dvd_trans`, `Nat.dvd_add`, …). The conclusion
    is matched against the goal; each premise is closed or matched against
    a hypothesis, which also fixes variables the conclusion leaves open;
  - citation of an earlier native theorem;
  - **induction** on ℕ (`Nat.rec`) and, since 0.9.0, on the project's
    inductive types (their recursor). Each case gets one hypothesis per
    recursive field, and steps can also close by **congruence**: a
    constructor on both sides, each field equal by any closer
    (`node(mirror(mirror(l)), v, …) = node(l, v, …)` from the hypotheses).
    - Since 0.48.0, on a value of an **indexed family** or a derivation of
      an indexed predicate (`v: Vec(α, n)`, `h: Le(a, b)`), its indices
      variables: the motive generalizes them, with the binders before the
      variable that mention an index and that the goal uses. A second
      attempt keeps the binders that do not depend on the variable fixed,
      as Lean's `induction` does, so the hypothesis is an implication,
      used by modus ponens.
    - Since 0.49.0, on a **reflexive** type: a function field's
      hypothesis is `∀ n, P(f(n))`.
  - Facts also come from definitions: a hypothesis whose definition
    computes to a conjunction gives its two parts (since 0.48.0), one that
    computes to `False` closes any goal (since 0.49.0). Arithmetic
    unfolds a definition to a literal (`total(nil)` is 0), and computes a
    project recursor at a constructor (`size(succ(succ(x)))` is `size(x)
    + 2`).

  Instance laws are proved natively too (since 0.13.0): a law's
  obligation is its statement at the instance's fields. The law, a
  definition, is unfolded and its λ fields β-reduced.

  Anything else is reported with the reason it needs Lean.

  The prover's searches compare terms with a small reduction budget, so
  a "no" stays cheap; the kernel's check of the final proof is not
  budgeted that way.

On the automation benchmark, **all 44 obligations are proved, certified
and verified with no Lean installed** (16 in 0.7.0, 25 in 0.8.0, 29 in
0.9.0, 30 in 0.11.0, 32 in 0.13.0, 34 in 0.14.0, 38 in 0.16.0, 41 until
0.49.0; the three added in 0.50.0 are closed by Mathlib lemmas; see
`example/automation/README.md`, pinned by
`test/native/native_benchmark_test.dart`), its hand-written `by:` blocks
included. Five of them are obligations Lean's strategies leave open:
`pow2_ge_square` and its search variant, `two_dvd_consecutive`,
`six_dvd_three_consecutive` and `le_of_dvd_pos`. The 20-module benchmark
proves **all 23** natively (2 in 0.16.0, 16 in 0.17.0, 22 in 0.18.0),
most of them `by:` blocks, and `example/prooflang_project` all 4 (pinned
by `test/native/native_examples_test.dart`).

**Type classes** (since 0.20.0, `native_instances.dart`):
- **Instance parameters** (`inst: Group(G)`) elaborate as binders of their
  class.
- **Class operations at their carrier** (`e * a`, `1`, `inv(a)`, `≤`)
  elaborate through an instance found by a breadth-first search. It starts
  from the instances at hand, local or global (a definition typed `C T`),
  and follows the classes' parent projections (`Group.toDivInvMonoid`,
  `MulOneClass.toMul`, …).
- **Lemmas' instance arguments** (`inv_inv`'s `[InvolutiveInv G]`) are
  synthesized the same way: as soon as their class is known, or after
  matching (`rw [mul_one]`).
- **Over a class, a strategy** also tries a small portfolio: the unit and
  inverse laws (`mul_one`, …) on the goal, or on a `∀` hypothesis at the
  unit (`h 1`).

Lean's instance attributes are not in the kernel's environment, so the
path found may differ from the one Lean's search takes. It is
definitionally equal, and checked like everything else.

**`by:` blocks** (since 0.17.0, `native_tactics.dart`) run natively for a
subset of Lean's tactics: `intro`, `exact` and `apply` (terms with
implicit arguments solved by unification, `⟨…⟩`, dot notation, nested
`by`, `+ - *`), `rfl`, `unfold`, `by_contra`, `constructor`, `exfalso`,
`assumption`, `induction … with` on ℕ, and (since 0.18.0) `rintro`,
`obtain` and `rcases` with `⟨…⟩`, names, `_` and `rfl` patterns. Since
0.19.0 also:
- `have` (named, `this`, `:= by` blocks), `show`, `refine` with `?_`,
  bullets `·`, `subst`, `by_cases`, and `|` alternatives in patterns;
- `rw`/`rwa`/`simp only` with rules (`←`, `at h ⊢`). A rule is matched by
  unification, its occurrences abstracted into a motive, and the rewrite
  proved by `congrArg` (`propext` for `↔`). Under binders, a rule `f x =
  …` rewrites `f` itself by `funext`. `simp only` unfolds the definitions
  among its rules;
- `induction` that generalizes the hypotheses mentioning its variable, as
  Lean's does, and `induction … using r` (`Nat.strongRecOn`). On a project
  type since 0.34.0, and since 0.49.0 one with parameters or indices
  (`Tree(α)`, `Vec(α, n)`, `Le(a, b)`): the indices distinct variables,
  generalized, and an implicit field unnamed in its case (`| cons x xs
  ih`), as in Lean;
- `simp only [f]` on a recursive definition folds what its unfolding
  leaves of a recursive call back into `f` (since 0.49.0: `length(xs) +
  1`, as Lean's equation lemma states it), so `rw [ih]` finds it;
- Lean propositions in terms: `∀`/`∃`/`fun` binders (their types found by
  unification), `¬`, `∧ ∨ → ↔`, relations, `∣`, arithmetic, `@f`,
  `(t).f`;
- `by` inside a term postponed until its type is known.

Any other tactic (`simp`, `omega`, `ring`, `norm_num`, …) hands its goal
to the native prover, which also splits a disequality `a ≠ b` into `a <
b` and `a > b`, and refutes contradictory hypotheses, as `omega` would. A
block it does not manage is left to Lean, as before. Nothing in it is
trusted: the proof term is checked by the kernel against the statement.
Names resolve as in the generated Lean: hypotheses, then the theorem's
namespaces, then the root; a Mathlib lemma at ℝ falls back to its fact
in `NativeReal.lean`, as no instance search is done.

**Claims and calculations** (since 0.19.0, `native_plans.dart`):
ProofLang's own structured proofs. Each claim and each link of a `calc:`
is proved natively by its own step, then they are assembled. The claims
become β-redexes under the context, and the links are chained by
`Eq.subst` or the carrier's transitivity. `strategy search` tries
`apply L` with each lemma the index offers, and the prover chains
implications as `omega` does: modus ponens, a case split on an order
comparison, witnesses taken from `∃` hypotheses.

**Finite sets** (since 0.21.0): `Finset`, `range`, `card`, `filter`,
images and `∏`/`∑` elaborate as Lean writes them. Their decidability is
synthesized as Lean's search finds it (`gcd n r = 1` by
`Nat.instDecidableCoprime`), and membership goes through `SetLike`. In
`by:` blocks: Lean's `calc`, `conv_lhs`/`conv_rhs => rw`, `rw` with a
definition's name, `≡ [MOD n]`, and `∏ x ∈ s, f`. The Mathlib snapshot
carries Mathlib's group-theoretic `Nat.ModEq.pow_totient` with its whole
proof, which the kernel re-checks on each build.

**ℝ arithmetic** (since 0.22.0, `native_real.dart`):
- **Ring identities** go through `grind`'s commutative-ring normaliser
  (`Lean.Grind.CommRing`), over ℝ by Mathlib's `CommRing.toGrindCommRing`.
  The kernel evaluates both sides' normal forms, then unfolds them to the
  goal's sides.
- **Linear arithmetic** works by contradiction, as Mathlib's `linarith`
  does. An exact simplex (`native_simplex.dart`) finds a Farkas
  certificate. The facts, scaled by it, sum to something positive that
  the normaliser proves is zero.
- **Nonlinear arithmetic** adds products of facts and squares of atoms,
  as `nlinarith`'s preprocessing does.

The proofs use small ℝ lemmas of `NativeReal.lean`, which the snapshot
carries with their proofs. The search is untrusted; the kernel checks the
result.

**Analysis basics** (since 0.23.0):
- `|x|` and the casts ℕ → ℤ → ℝ elaborate natively, as Lean writes them.
- In tactic blocks: `|t|`, `(t : ℝ)`, Lean's `binop%` cast, `max`, and
  `refine` holes under binders.
- `linarith` adds facts about its atoms: casts are nonnegative, `|t|`
  bounds `±t`, and `d · (x / d) = x` for a positive constant `d`.
- A Mathlib lemma whose instances the tactics cannot synthesize gives way
  to its ℝ fact in `NativeReal.lean`, including in `rw` and dot notation.

**Euclid** (`example/lean_to_prooflang/euclid`) proves all 12 of its
obligations natively, **Euler** (`…/euler`) all 18, the **inequalities**
example (`…/inequalities`) all 26, and the **limits** example
(`…/limits`) all 6. All four are pinned by
`test/native/native_examples_test.dart`.

Next, by value:
- more of ℝ: division in `ring` (fields), `max` in statements, and
  `positivity`'s own rules (functions such as `sqrt`, `exp`);
- more tactics: `cases`, `conv` beyond a rewrite, `simp` with lemma sets;
- decidability of more predicates (`Nat.Prime`), and `Finset` over other
  carriers.

## Plan

- **Stage 1 (0.6.0, done):** verification without Lean. Certificates, the
  kernel, `verify --offline`, statement linking, pins, and the no-Lean CI
  job.
- **Stage 2 (first fragment in 0.7.0; ring and hypotheses in 0.8.0;
  inductive types and polynomial combinations in 0.9.0):**
  building without Lean, as above. The fragment grows by the list above.
