# ProofLang type system

Deliverable 3, part 2.

## 1. The central decision: Lean is the authority

ProofLang's type theory **is** Lean 4's: the Calculus of Inductive
Constructions with a universe hierarchy, `Prop`, inductive types and
quotients. ProofLang does not define a weaker or different theory. Brief
§8.2 requires that verification semantics never be weaker than Lean's.

The Dart-side checker has two jobs:

1. **Early, readable diagnostics** in ProofLang terms ("`a` is a set, but `+`
   expects a number"), before generating any Lean.
2. **Inference that the surface syntax relies on.** It decides whether `x ∈ S`
   binds over a type or over a set, inserts implicit arguments that Lean
   cannot infer from ProofLang's curried calls, and chooses coercions.

It is **sound to under-approximate**. When the Dart checker cannot decide, it
emits the Lean term with the type left as `_` and lets Lean's elaborator
decide. Lean's errors are then mapped back (`PL5xxx`). The Dart checker must
never *accept* a term and then generate Lean that means something else. When
in doubt, it defers or rejects.

## 2. Type language

```
T ::= Sort u | Type u | Prop                    -- universes (Prop = Sort 0)
    | C(args)                                   -- constants: ℕ, ℝ, Set α, Group …
    | (x : A) → B | A → B                       -- Π, non-dependent →
    | (x : A) × B | A × B                       -- Σ, product
    | {x : A // P}                              -- subtype (written {x ∈ A | P} in a type position)
    | α                                         -- type variable / metavariable
```

## 3. Features by release

| Feature | Release 1 (Phases 2–3) | Later |
|---|---|---|
| `Prop`, `Type`, `Type u` | yes. Since 0.5.0, explicit levels: `Type(u)`, `Sort(max(u, v))`, `Type(u + 1)` (§5) | — |
| Dependent functions (Π) | yes | — |
| Dependent pairs (Σ) | yes | — |
| Type variables | yes, declared as parameters: `(α: Type, …)`. **Auto-bound** since 0.4.0: an unbound Greek letter in a signature becomes `{α : Type}` (universe 0; `language_spec.md` §4). Any other unbound name is still `PL2006` | universe-polymorphic auto-binding (`Type u`) |
| Implicit arguments | inserted for std signatures (`max`, `inv`: `{α : Type} → …`). Since 0.4.0, also `{α: Type}` parameters in ProofLang, inferred at every use | — |
| Typeclass constraints | yes, for std classes (`Group`, `Field`, `LinearOrder` …) via `[inst]` in generated Lean. Since 0.4.0, also user classes (`class Name(…):`), found by Lean's instance search | — |
| Subtypes | yes | — |
| Coercions | ℕ → ℤ → ℚ → ℝ → ℂ, inserted as `↑`. Since 0.5.0, also user coercions (`coercion f`), applied explicitly as `f(x)` and chained into the tower. Since 0.136.0, `(n: R)` from ℕ or ℤ to a ring | from ℚ to a field |
| Inductive types | used (ℕ, lists, from std). Since 0.4.0, also `inductive` declarations, with constructor patterns in `match`; positivity and termination are checked by Lean. Since 0.5.0, indexed families (`→ ℕ → Type`, constructor result types) and `mutual inductive` groups | mutually recursive definitions |
| Propositions as types | yes. Hypotheses are binders of `Prop` type; since 0.79.0 one of a `∀` or `→` type applies as the function it is (`h(a)`), since 0.140.0 so does one of `s ⊆ t` or of a negation (`language_spec.md` §4.1), and a term meets an expected implicit `∀ {a}:` under an introduced λ, as in Lean | — |
| Structures | yes, as Lean `structure`s whose laws are `Prop` fields. A `class` is a structure found by instance search | — |

## 4. Inference

The Dart checker uses bidirectional checking with first-order unification
over metavariables. That is enough for what the surface syntax needs:

- binder domain classification (`Type` versus `Set α`)
- numeric literal typing: from the expected type if there is one, otherwise from the
  other operand. A natural literal that nothing constrains defaults to `ℕ`, as
  in Lean. A decimal defaults to `ℝ`; Lean would pick `Float`, so Phase 3
  emits `(2.5 : ℝ)` explicitly. *(This replaces the plan's earlier "ambiguous
  literal is an error": following Lean's default is less surprising and loses
  nothing, because the chosen type is recorded on the literal and is visible
  in the IR.)*
- arithmetic operator resolution through the std operator table
  (`+ : α → α → α` given `[Add α]`)
- coercion insertion along the numeric tower, **at the leaves**, as Lean's
  `binop%`/`binrel%` elaborators do it (since 0.24.0). An arithmetic
  expression (`+ - * / %`, negation, the base of `^`) is one tree, and so
  are a comparison's two sides (`= ≠ < ≤ > ≥`; not `∣`). Each leaf (a
  name, numeral, call or ascription) is elaborated on its own. The tree's
  type is the largest number type among the leaves and the expected type,
  and each leaf of a smaller number type is cast there. So `1 / (n + 1)`
  at ℝ with `n ∈ ℕ` is `1 / (↑n + 1)`, real division, never `↑(1 / (n +
  1))`. A call's arguments keep their own types (`g(n - 1)` with `g` on ℕ
  is truncated subtraction, its result cast), and natural division under a
  cast takes an explicit ascription, `(1 / (n + 1) : ℕ)`. A leaf also takes
  a declared `coercion f` (`-p` at ℤ is `-f(p)`). Until 0.23.0, the smaller
  operand was cast whole. Two forms Lean rejects are errors here too: `∣`
  between different number types (it is no `binrel%`; ascribe a side), and
  `|·|` on ℕ (no additive group; ascribe the operand to ℤ or ℝ).
- a cast from ℕ or ℤ to a type off the tower, `(n: R)` (since 0.136.0): the
  same `IrCoe`, but only at an ascription, whose operand is no arithmetic.
  The checker searches for `NatCast R` or `IntCast R` as Lean does, over
  closed lists of the classes and types that give one, read off Lean's own
  instance search (`lib/src/std/number_casts.dart`): a local instance at `R`,
  or a family's (`[∀ i, Ring (π i)]`); a function type by its codomain, a
  square matrix by its entries, with a zero for them and decidable equality
  of its indices; since 0.138.0 a polynomial, from ℤ by a `Ring` of its
  coefficients, and `WithBot` and `WithTop` by their argument, from ℕ alone; since
  0.162.0 polynomials of many variables and monoid algebras, the latter by a class
  of their exponents too, and quaternions by a `Ring` of their parts.
  A declared `coercion f` between the two types comes first.
  Anything else is a type mismatch, whose hint gives the cast where there is
  one. In the generated Lean, an operand whose text does not tell its type
  states it, as in `(↑(max (2 : ℕ) (3 : ℕ) - (5 : ℕ)) : ℝ)`: Lean would read
  `↑(max 2 3 - 5)` as a real difference
- coercion through a visible user coercion `f: A → B` where a `B` (or a
  type above `B` in the tower) is expected and an `A` is given. The
  inserted call is an ordinary `f(x)` in the IR, so it hashes exactly as if
  written by hand.

Higher-order unification, typeclass resolution beyond lookup in the std table, and
definitional unfolding are **left to Lean**. The Dart checker gives up locally:
it emits `_` (an `IrHole`) and a `PL3900` *info* diagnostic, which
`prooflang check --info` shows.

Implementation notes (`lib/src/types/unifier.dart`, `lib/src/semantics/elaborator.dart`):

- **Locally nameless terms.** Locals are free variables while elaboration is
  under a binder, and are abstracted to de Bruijn indices when the binder
  closes. Metavariables are always instantiated *before* abstraction.
  Otherwise a metavariable solved with a type that mentions a local, such as
  `1 : ?m` with `?m := G`, would let that local leak out of its binder.
- **Weak-head normalization is β only.** Definitions are never unfolded by
  it, which is what keeps the checker an under-approximation of Lean; the
  fallbacks below unfold, only where a comparison failed or a function type
  is needed.
- **Fallbacks after a failed comparison** (since 0.65.0). Since 0.69.0 each
  starts from the state before the failed attempt: its assignments are
  rolled back, as Lean's unifier backtracks (before, the fallbacks ran
  only when the attempt had solved nothing). They apply in this order:
  - A metavariable applied to distinct parameters, as in `?β x` against
    `α`, is solved as Lean solves it: `?β := λ x: T ↦ α`, with `T` the
    parameter's type. Since 0.92.0 a solution that does not mention its
    parameters (a coercion's result family, `λ _ ↦ α`) takes `T` from the
    metavariable's own type instead, as the constant approximation does:
    Lean's family comes from the instance's type, whose binder is the
    coercion's domain (`SetElem(s)`), not the parameter's type
    (`Subtype(…)`, its unfolding).
  - A *transparent extern* (`extern … unfolds to body`, language spec §4)
    at the head of either term is unfolded, and the comparison is tried
    again. Since 0.78.0 also a non-recursive `definition` (its body), as
    Lean's elaborator unfolds one at default transparency; a recursive or
    mutual one never. Since 0.85.0 also a *projection extern* (`extern …
    projects field N of Ctor`) applied to its constructor, which reduces
    to the field (`PLiftDown(PLiftUp(x))` is `x`), as Lean's projections
    do at any transparency, instance search included. Since 0.88.0 also a
    *recursive extern* (`unfolds to match n: …` mentioning itself), but
    only where its match reduces at the arguments (`NatIterate(f, 0, x)`
    is `x`; at a variable `n` it does not unfold), as Lean's unifier
    unfolds a structurally recursive definition at a constructor.
  - (Since 0.87.0) *A bounded quantifier* `∀ a ∈ S: P` meets its
    unbounded form `∀ a: T: a ∈ S → P` (`∃` likewise, with `∧`), as the
    binder notation is defined and the semantic hash reads it.
  - (Since 0.87.0) *Membership in an `Option`* `a ∈ x` meets `x =
    OptionSome(a)`, Lean's definition of that instance, where the other
    side is such an equation (its `Option.some` told by its Lean name).
  - (Since 0.94.0) *A coercion of `Equiv.refl`*: `⇑(Equiv.refl α) x`, or
    of `(Equiv.refl α).symm`, meets `x` (Lean's `Equiv.refl_apply` and
    `refl_symm` are `rfl`). Told by Lean name (`DFunLike.coe`,
    `Equiv.refl`, `Equiv.symm`), at Lean's own instance
    (`EquivLike.toFunLike` of `Equiv.instEquivLike`, or one left to
    search). The importer keeps a concrete equivalence's coercion folded,
    so this one reduction is stated rather than unfolded.
  - (Since 0.93.0) *Membership approximation*: a metavariable applied to
    one value, `?p(t)`, against `t' ∈ s` (or `∉`) with `t` and `t'`
    unifiable is `λ x ↦ x ∈ s`, as Lean's first-order approximation solves
    `?p t =?= Membership.mem s t'` (the element is the application's last
    argument). Tried before the constant approximation, which cannot
    abstract `t` (`Subtype.coind f h`'s `?p (f a)` against `f a ∈ p`).
  - (Since 0.69.0) *Constant approximation*: a metavariable applied to
    values that are no pattern, as in `?β (e x)` against `α` (a
    coercion's result family, which only Lean's instance search fixes),
    is `λ (a: A), α`, typed by the metavariable's own type.
  - (Since 0.71.0) *Membership in a set builder*: `a ∈ {x: T | P}` is
    `P` at `a`, as Lean unfolds it (`Set.mem_setOf_eq` is `rfl`), so
    `Decidable(p(a))` meets `Decidable(a ∈ {x | p(x)})`; `a ∉ {x: T | P}`
    is `¬P` at `a`. Not a bounded
    builder (`{x ∈ S | P}`, possibly a Finset's filter).
    Since 0.89.0 the collection is read with what unfolds at its head
    unfolded, transparent externs and (outside instance search)
    non-recursive definitions, within the unification's unfolding budget
    (`f(a) ∈ SetRange(f)` is `∃ y: f(y) = f(a)`; with `definition
    Evens: Set(ℕ) = {n | Even(n)}`, `a ∈ Evens` is `Even(a)`), and Lean's
    class operations at `Set` are their definitions: `a ∈ insert b s`
    (`Insert.insert`) is `a = b ∨ a ∈ s`, `a ∈ {b}` (`Singleton`) is `a =
    b`, `a ∈ sᶜ` (`Compl`) is `¬a ∈ s`. Each is recognized by its Lean
    name (or the root name Lean exports it as, `insert`), at `Set(T)` (its
    type argument) and Lean's global instance (its
    instance argument left to search); a local instance on `Set` is not
    told apart, as for `Option`.
    Since 0.91.0 also `∪`, `∩` and `\` of sets: `a ∈ s ∪ t` is `a ∈ s ∨ a
    ∈ t`, `a ∈ s ∩ t` is `a ∈ s ∧ a ∈ t`, `a ∈ s \ t` is `a ∈ s ∧ ¬a ∈ t`
    (`Set.union`, `inter` and `diff`'s definitions). The same operators
    also stand for a `Finset`'s (whose membership in them is no
    definitional `∨`/`∧`) and pointwise ones, and the unifier keeps no
    types: the elaborator tells it an operand's type where that is cheap
    to tell (a local's, a constant's, an application of one), and the
    operation is read only when its left operand is so shown to be a
    `Set`, or is a set builder or another such operation. Under a binder,
    where no such type is known, it is not read.
    Since 0.135.0 `a ∈ ↑s`, the coercion of a finite set, a subgroup or the
    like to a set (`SetLike.coe` at an instance left to search), is `a ∈ s`,
    as Mathlib defines `∈` there (`SetLike.mem_coe` is `Iff.rfl`). Against
    `a ∈ ?t`, with `?t` known to be no set (made for a parameter `{t:
    Finset(α)}`), it is read so at once: `?t` is `s`, not the set `↑s`; so
    are `a ∉ ↑s` and the bound of `∀ x ∈ ↑s`. Not while a local
    `Membership`, or a second `SetLike`, is at the type of `s` (or bound
    inside the terms compared): `∈` there may be at another instance than
    `↑s`.
  - (Since 0.78.0) *Negation*: `¬p` is `p → False` (Lean's `Not`), so a
    hypothesis `h: p → False` meets `¬p`, and the converse.
  - (Since 0.144.0) *Category theory's arrows*: `X ⟶ Y` (Lean's
    `Quiver.Hom`) meets the type its category defines it to be. Between
    functors it is `NatTrans F G`, between cones, cocones and objects of a
    comma category their own morphisms, in a product category the pair `(p.1
    ⟶ q.1) × (p.2 ⟶ q.2)` (so `f.1` is its component), and in an opposite
    category `(unop Y ⟶ unop X)ᵒᵖ`. Only at Mathlib's own instance, or one
    left to search: a local `Category(Functor(C, D))` makes another arrow.
    Since 0.145.0 also in the shape of an equalizer, whose arrows are a
    `WalkingParallelPairHom`.
  - (Since 0.144.0) *A functor applied to an object*: `(F ⋙ G).obj X` is
    `G.obj (F.obj X)`, `(𝟭 C).obj X` is `X`, and a constant functor's value
    is its constant (Mathlib's `Functor.comp_obj`, `id_obj` and
    `const_obj_obj`, each `rfl`).
  - (Since 0.144.0) *Structures*: `op (unop X)` is `X`, as Lean's η for
    structures has it, and two applications of one constructor (a Lean name
    ending in `.mk`) are equal when their data are, whatever their proofs:
    Lean's proof irrelevance.
  - (Since 0.145.0) *A numeral in Lean's own form*: `OfNat.ofNat` at `ℕ` and
    Lean's own instance (`instOfNatNat(0)`) has the value of its numeral, so
    `NeZero(0 + 1)` is `NeZero(1)` where a type keeps that form.
  - (Since 0.147.0) *Natural numbers by definition*: `Nat.succ(n)` is `n + 1`
    for any `n` (before, only against a numeral), `Nat.succ(n) - 1` and `n + 1
    - 1` are `n`, closed subtraction has its value, which stops at 0, and `a <
    b` at `ℕ` is `a + 1 ≤ b` (`Nat.lt`).
  - (Since 0.147.0) *`a ≠ b`* is `¬a = b`.
  - (Since 0.147.0) *Objects over another*: the category of `Over X`, `Under
    X`, `StructuredArrow` and `CostructuredArrow` is that of the comma objects
    they are, and their arrows are its. The one object of `Discrete PUnit` is
    equal to itself however it is written (`X.right`, of an `X` over another),
    and `(Functor.fromPUnit X).obj j` is `X`. Arrows between monoid objects
    (`Mon`, `AddMon`) and between lax monoidal functors are their morphisms.
  - (Since 0.147.0) *A definition that leaves an instance to search* unfolds.
    The hole is the definition's own instance parameter where one alone has the
    type needed; any other instance stays a hole, as in an extern's unfolding.
    One that leaves a type to infer still does not unfold: the hole would match
    anything.
  - (Since 0.148.0) *Arrows of a named category*: `X ⟶ Y` between objects of a
    type `D` is `D.Hom X Y`, as Mathlib defines it for its concrete categories
    (`GrpCat`, `ModuleCat`, `TopCat`), at the category's own instance
    (`D.instCategory`, or `D.category`) only.
  - (Since 0.148.0) *An object rebuilt from its parts* is the object, also when
    an instance among them is left to search and whichever of Mathlib's names
    the constructor has (`GrpCat.of ↑X` is `X`).
  - (Since 0.148.0) *Sums at `ℕ`* are compared once the numerals at their end
    are added up: `n + 1 + 1` is `n + 2`, and `t + 1` against `n + 2` makes `t`
    `n + 1`.
  - (Since 0.148.0) *A category's zero arrow* with its instance stated is the
    numeral `0`.
  - (Since 0.149.0) *η for functors and pairs*: `F ⋙ 𝟭 D` is `F`, and `(p.1,
    p.2)` is `p`. One side is written out (or unfolds to `Functor.mk`), and
    each of its parts is compared with the other side's: a functor's action on
    arrows as well as on objects. Not while either still has something to solve.
  - (Since 0.149.0) *Arrows of an opposite category*: `𝟙 (op X)` is `(𝟙 X).op`,
    and `g.op ≫ f.op` is `(f ≫ g).op`, as Mathlib's `CategoryStruct.opposite`
    defines them, at its own instance only. Read back with `unop`, they are the
    category's own: `(𝟙 (op X)).unop` is `𝟙 X`.
  - (Since 0.149.0) *The order of `Fin n`* is the one of the values: `1 ≤ 1 + 1`
    at `ℕ` meets `1 ≤ 2` at `Fin 4`. Only for numerals below `n`, which are not
    reduced modulo it, and for `⟨k, h⟩`.
  - (Since 0.149.0) Two applications of constants are compared argument by
    argument, never without their last ones, which spent the unfolding budget on
    comparisons that could not succeed: `(F ⋙ G).op` is now `F.op ⋙ G.op`.
  - (Since 0.150.0) *Cases*: what Lean makes of a definition by cases, a type's
    `casesOn` or a constant `f.match_1` of a `match`, reduces at a value one of
    its cases has the form of: `Shape.casesOn Shape.first a b` is `a`. The cases
    are read off the extern's type, so none is declared. The first that fits is
    taken, as in Lean, and only once each before it is ruled out: a value that
    may still have an earlier form (a variable, or a constant no case names)
    keeps the whole as it is. Values at `ℕ` are zero or a successor, and those
    of `Fin n` are the numerals below `n`.
  - (Since 0.150.0) *Compositions*: `(f ∘ g) x` is `f (g x)`. Those of functors
    associate, and `(F ⋙ G).map f` is `G.map (F.map f)`.
  - (Since 0.150.0) *A natural transformation* is the one of its components, as
    a functor is that of its parts. An arrow of a discrete category is the
    equation of its ends (`Discrete.Hom`), and one that Mathlib names after its
    objects' type with `Morphism` is that structure (`BiconeMorphism`).
  - (Since 0.151.0) *Arrows of an induced category*: `X ⟶ Y` between the objects
    of a category Mathlib induces from another by a projection (`Grp C` from
    `Mon C`, a full subcategory, `SheafedSpace`, `FiniteGrp`, `CompHausLike`) is
    `InducedCategory.Hom X Y` along it. In `Cᴹᵒᵖ` it is `(unmop X ⟶ unmop
    Y)ᴹᵒᵖ`. Only at Mathlib's own instance.
  - (Since 0.151.0) *`X ⊗ Y` and `𝟙_`* are what the monoidal structure defines:
    `mop (unmop Y ⊗ unmop X)` in `Cᴹᵒᵖ`, `op (unop X ⊗ unop Y)` in `Cᵒᵖ`, and
    `F ⋙ G` between endofunctors, there only where that structure is stated.
  - (Since 0.151.0) *`0`, `1` and `-a` as Lean's constants write them*, where
    their instance is left to search, meet the numeral and the negation:
    `Quaternion(R)` is `QuaternionAlgebra(R, -1, 0, -1)`, unfolded.
  - (Since 0.152.0) *Modules as objects*: the elements of `ModuleCat.of R X` are
    `X`'s, those of a module with its scalars restricted are the module's, and
    `X ⊗ Y` and `𝟙_` there are `TensorProduct R X Y` and `R`. A module made of
    another's elements with other operations is not that one: a structure rebuilt
    from the fields of a value is the value only at the same parameters.
  - (Since 0.152.0) *Two proofs* are equal also where their proposition is a
    constant declared to give `Prop` (`IsTopologicalAddGroup W`), not only one
    written with `=`, `∧` and the like.
  - (Since 0.153.0) *Representations as objects*: `Rep.of ρ` has the type and the
    action it is made of, `X ⊗ Y` is `Rep.of (X.ρ.tprod Y.ρ)`, `𝟙_` is the
    trivial representation on `k`, and `(forget₂ (Rep k G) (ModuleCat k)).obj A`
    is the module `ModuleCat.of k A.V`. Each is `rfl` in Mathlib.
  - (Since 0.153.0) *The lattice of a linear order*
    (`instDistribLatticeOfLinearOrder`) has that order: `0 < p` read through
    either is one statement.
  - (Since 0.153.0) *An implicit argument that would name a variable bound further
    in* is an error at the declaration. It has no value where it stands.
  - (Since 0.154.0) *Diagrams of limits*: `(cospan f g).obj` is `X`, `Y` and `Z` at
    its three points, for `f : X ⟶ Z` and `g : Y ⟶ Z`, and its two arrows map to
    `f` and `g`; so do those of `span`. The point of `Fork.ofι ι w`, and of
    `KernelFork.ofι`, is where `ι` starts, and its arrow is `ι`; `Cofork.ofπ`
    likewise. Each is `rfl` in Mathlib.
  - (Since 0.154.0) *Arrows between arrows*: `F ⟶ G` between two arrows of `Cat` is
    `Cat.Hom₂ F G`, and between two presheaves on a space a natural
    transformation, at Mathlib's own instance.
  - (Since 0.154.0) *The universe of a member of a local family* (`α(i)`, for `α:
    ι → Type(u)`) is the family's, read through a definition where that is a
    function type only unfolded (`TypeVec n`).
  - (Since 0.155.0) *Two proofs* are equal also where one is a hypothesis: `d k w`,
    for `w: f ≫ k = 0`, meets `d` at another proof of that equation. A structure
    rebuilt from its own fields is itself whatever proves its laws, so
    `(op S).unop` is `S` for a short complex `S`.
  - (Since 0.155.0) One comparison unfolds at most 256 constants, from 128: the
    data of a short complex in the opposite category takes more.
  - (Since 0.157.0) *What `X ⊗ Y` is made of*: `(M ⊗ N).X` of monoid and group
    objects is `M.X ⊗ N.X`, and so is an object of a full subcategory; `(F ⊗
    G).obj j` is `F.obj j ⊗ G.obj j`, of simplicial sets too; `(p ⊗ q).1` is `p.1
    ⊗ q.1` in a product of categories; `X ⊗ Y` of types is `X × Y`, and the points
    of one of spaces are the pairs of theirs. Over an object, `(Y ⊗ Z).left` is
    the pullback of `Y.hom` and `Z.hom`, only where Mathlib's structure is
    stated, as none is a global instance. A monoidal category acts on itself by
    `⊗`. Not where a local instance may give another structure. Each is `rfl` in
    Mathlib.
  - (Since 0.157.0) *Arrows of graded objects*, and of families of objects, are
    families of arrows: `f : X ⟶ Y` has `f i : X i ⟶ Y i`.
  - (Since 0.157.0) *Restricted representations*: `Rep.res (g.comp f) C` is
    `Rep.res f (Rep.res g C)`, and `Rep.res (MonoidHom.id G) A` is `A`. The maps
    restricted along are compared in order.
  - (Since 0.157.0) *Maps of algebra and what they come from*: `⇑e.toMonoidHom` is
    `⇑e`, and so for the other maps between groups, rings, algebras and modules
    whose `coe_to…` lemma is `rfl`. The coercion's instance is one left to search,
    or the one the map's type declares (`MonoidHom.instFunLike`).
  - (Since 0.157.0) *Numbers in Lean's own form*, as a definition over any type
    has them at ℕ: `HAdd.hAdd n 1` is `n + 1`, and `OfNat.ofNat 1` at ℕ's own `1`
    is `1`. ℕ's order is found by any of Lean's names for it.
  - (Since 0.157.0) *`p.1` and `p.2`* where the type of `p` is a pair only once
    unfolded, and *the members of a formal language*, which are lists.
  - (Since 0.158.0) *Arrows that are a type of what their ends are made of*: in a
    sum or a join of two categories, `inl X ⟶ inl Y` is `ULift (X ⟶ Y)`; between
    quivers, `V ⟶ W` is `Prefunctor V W`; in the free category on one, `a ⟶ b` is
    `Quiver.Path a b`; in the fundamental groupoid, a class of paths. Only at
    Mathlib's own category. A functor out of a sum or a join is, on each side,
    the one it is made of there.
  - (Since 0.158.0) *Open sets*: `x ∈ ⟨s, h⟩` is `x ∈ s`, and `x ∈ (Opens.map f).obj
    V` is `f x ∈ V`. The preimage under `f ≫ g` is that under `f` of the one under
    `g`, and that of the whole space the whole space. The sections over `V` of a
    presheaf pushed forward along `f` are those over the preimage of `V`. The map
    of spaces under `f ≫ g`, of schemes, is the composition of theirs.
  - (Since 0.158.0) *Quotients*: `G ⧸ s` is the `Quotient` of the relation of its
    cosets, and `R ⧸ I` is one at either of Mathlib's instances for an ideal.
  - (Since 0.158.0) *Homology data carried along a functor*: `(h.map F).K` is
    `F.obj h.K`, and `(h.map F).i` is `F.map h.i`.
  - (Since 0.158.0) *Tangent spaces*: the instances of `TangentSpace I x` are those
    of the vector space it is, where both come from one in scope. A derivative
    with values in `E` has them in the tangent space of `E`.
  - (Since 0.159.0) *Functors that agree*: two functors, one of them `𝟭 C` or `F ⋙
    G`, are one where they take every object and every arrow to the same, so
    `Iso.refl` is an isomorphism between them. Cones, objects and arrows of comma
    categories, isomorphisms and opposites are compared by their parts too, by η
    for structures, and a `match` on a pair reads `p` as `(p.1, p.2)`.
  - (Since 0.159.0) *Objects a definition builds*: the product in a center is
    `Center.tensorObj`; the category of a simplex `⦋n⦌` is that of `Fin (n + 1)`;
    the cycles of a short complex of modules are the kernel of its second map.
  - (Since 0.159.0) *Maps and sums*: `⇑(g.comp f) x` is `⇑g (⇑f x)`, and an
    identity map gives `x`; `Sum.elim f g (inl a)` is `f a`; every arrow has the
    property `⊤`; `H ≤ K` of subobjects is `↑H ⊆ ↑K`. Not at a local instance.
  - (Since 0.159.0) *More collections*: `∈` is read of Young diagrams, structure
    groupoids, congruences, simplicial complexes, divisors, subspaces of a
    projective space and definable sets, whose elements' type is built of their
    arguments.
  - (Since 0.160.0) *A table of equations*
    (`lib/src/types/definition_equations.dart`): what a definition of Mathlib is
    where it meets what another builds, one line each, as `(F ⋙ G).obj X` is
    `G.obj (F.obj X)`. A test has Lean check that every line holds by definition.
    Some of the steps above are lines of it. New ones read monoid and group
    objects under a functor (`(F.mapGrp.obj A).X` is `F.obj A.X`), the external
    product of two functors, a pseudofunctor composed with another and the functor
    of an arrow of `Cat`, formal coproducts, chosen pullbacks, objects a group acts
    on, a complex of one object, and comma categories with properties of their
    arrows, moved along a transformation. A line may ask for Mathlib's own instance:
    it does not apply at a local one. Since 0.161.0 homology data carried along a
    functor and functors out of a sum or a join, above, are lines of it too. Since
    0.162.0 so are a map of monoids restricted to a submonoid, at an element, and
    the objects whole that Mathlib's chosen pullbacks give.
  - (Since 0.162.0) *One instance, by two ways*: two projections by the parents of
    classes, from one local instance or one member of a family of them, to one class
    at one type are equal: a semiring's zero as its additive monoid's and as its
    `MulZeroClass`'s. Not from a structure that is no class, whose `toX` may convert
    it.
  - (Since 0.162.0) *Arithmetic at an instance*: `HMul.hMul` at a local instance's
    `Mul` is `a * b`, and so for `+`, `-` and `/`, as `le{i}(a, b)` is `a ≤ b`:
    only while no other local instance may provide the operator.
  - (Since 0.162.0) *Every point of a space* is in the open set `⊤`: `x ∈ ⊤` is
    `True`.

  Lean takes these steps too, and checks each unfolding with `rfl`. The
  constant approximation is a guess Lean may not make; it is tried only where
  unification would fail, so it turns an error into an acceptance that Lean (and the
  importer's self-check) then judges, never an acceptance into an error.
- **η** (since 0.69.0). `λ i: α ↦ f(i)` unifies with `f`, as Lean's
  definitional equality has it, and the semantic hash η-reduces
  (`semantic_model.md` §5).
- **Implicit arguments, as Lean's elaborator fills them** (since 0.69.0).
  A value whose type is not known yet (an unsolved metavariable, or one
  applied) given an argument is a function: its type is `?A → ?B`, solved
  by the argument and the expected type (`default(x)`, `default` at `α →
  β`). And an implicit argument's type is its solution's: `Eq.trans`'s
  `{a}` solved as `A: Sort(v)` fixes its `{α}`, which `A = B` (no type
  argument in ProofLang) does not mention. The Lean backend writes such a
  call with what Lean cannot infer: `(@default (α → β)) x`.

  Since 0.71.0:
  - **The expected type first** where an argument alone would solve an
    implicit ambiguously. When an explicit parameter's type applies an
    unsolved metavariable (`Exists.intro {p} (w) (h : p w)`), the call's
    result type is unified with the expected type before the arguments are
    elaborated, as Lean's `propagateExpectedType` does. From `h : a = a`
    alone, `?p a` could be `λ x ↦ x = x`; from `∃ x, x = a` it is Lean's.
    Since 0.147.0 also for an arrow between objects of a named type
    (`Over.homMk(f)`, whose `f: U.left ⟶ V.left` does not tell `U`).
    Elsewhere the arguments still come first.
  - **A λ that outruns its expected type** (since 0.94.0): a λ argument
    with more binders than its expected type gives it, that type ending at
    an unsolved metavariable (`λ x ↦ λ y ↦ …` against `a → ?c`), is
    elaborated after the others and after the call's type has met the
    expected one, as Lean postpones a `fun` it cannot type. `Or.elim`'s
    motive is then the expected `Injective(f)`, not the λ's unfolded type.
  - **A λ's result type mentions no variable of the λ** (since 0.144.0)
    where one type is expected for every argument, as `Y` in `ofHom({X, Y},
    h: X → Y)`. It is reduced until it does not (`(extend t f).pt` is the
    point `f` ends at), as Lean does, and is a type error when it still
    does. Before, the variable escaped, and the compiler stopped with an
    internal error. Since 0.145.0 the same holds of the terms of `∑` and `∏`
    and of the values of a set image `{f(x) | x ∈ S}`.
  - **A declaration's own parameters** may be what a value's type fixes.
    The types of solved implicits are compared before a theorem's,
    axiom's or law's statement is abstracted over its parameters, so
    `rfl`'s `{α}` in a theorem over `α` is that `α`, not a hole.
- **Membership over any collection** (since 0.71.0). `a ∈ s` and `∀ a ∈ s`
  with `s` neither a set nor a Finset are accepted when an instance of
  Lean's `Membership(α, T)` (an `extern class`) with `T` the type of `s` is
  in scope; `a` is then of type `α`. Lean finds the same instance for `∈`.
  A collection whose type is not known yet picks no instance. Since 0.135.0
  an instance counts however it is bound (`∀ {i: Membership(α, T)}`), as
  Lean takes any local of a class type. After these come a list's, a
  multiset's, an option's, an array's or a filter's own instance, then one of
  Mathlib's `SetLike(T, α)` in scope, then its global ones
  (`language_spec.md` §5.2), in the order Lean's search tries them.
- **Instances of propositions and families of instances** (since 0.71.0).
  A binder whose type is a class's is an instance even when the class is a
  proposition (`h: Fact(p)`, `Nonempty(α)`), and when the class is at the
  end of Πs or `∀`s (`d: (x: α) → Decidable(P(x))`, `∀ i: Nonempty(α(i))`),
  as Lean's `isClass?` sees them. Both were hypotheses or variables
  before, explicit where Lean's were instances.
- **An unbounded `∀` is a Π** (since 0.65.0). `∀ x: α: P` and `(x: α) → P`
  unify part by part, as in Lean, where both are the same term.
- **Instance law goals are β-normalized**, so they read `∀ a: ℕ: 0 + a = a`
  and not `(λ a b ↦ a + b)(0, a) = a`. This is definitional, so the
  proposition is unchanged.

## 5. Universes

The Dart model represents levels as `zero | succ ℓ | max ℓ ℓ | param u`,
folded so that equal levels compare equal (`max(u, u)` is `u`, and
concrete levels are numbers).
- **Surface syntax.** `Type(l)` and `Sort(l)` take a level: a universe
  variable (any name, in its own namespace, so `u` never clashes with a
  term `u`), a natural, `l + n`, or `max(a, b)`. A declaration's universe
  variables are the ones it uses.
- **Equality** (exact since 0.142.0). Two levels are equal when they are at
  every value of their variables: `max(u, v) + 1` is `max(v + 1, u + 1)`, and
  `max(1, u + 1)` is `u + 1`.
- **A constant's levels** (since 0.142.0). An extern may declare its universe
  parameters, and a use then states them, `Cardinal.{u}`
  (`language_spec.md` §4). Stated levels are those of its type, and unify
  with another use's; where a use states none, unification solves them where
  it can, and does not compare what it cannot: Lean decides.
- **Generated Lean.** The module declares `universe u v` for every variable
  it uses, and prints `Type u` and `Sort (max u v)`, and a constant's stated
  levels, `Cardinal.{u}`.
- **Importer.** It states the levels of a constant whose parameters do not fix
  them all (`Cardinal.{u}`, `Small.{w, v}`, `Cardinal.lift.{v, u}`), and those
  of a function used without the argument that would, as the `pred` in
  `Surjective(pred.{u})`. Every other constant is written without. Lean's
  `imax a b` has no ProofLang spelling. It imports only when concrete, since
  `imax u 0` is `0` while `max u 0` is `u`. A declaration with a non-concrete
  `imax` is reported, not approximated.
