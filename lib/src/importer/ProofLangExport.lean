/-
Copyright © 2026 Graciliano M. P. All rights reserved.
This code is governed by the Apache License, Version 2.0.
Please refer to the LICENSE and AUTHORS files for details.

ProofLang's Lean-side exporter (`doc/lean_backend.md` §6.1).

Reads a compiled Lean module and writes declarations as JSON, with their
types as elaborated `Expr` trees. ProofLang imports from these trees rather
than parsing Lean source: Lean's syntax is extensible (Mathlib defines new
notation constantly), but every declaration ends up as an `Expr`.

ProofLang compiles this file and calls `exportTo` from one that imports it and
the module. By hand, inside a Lake workspace that can import the module (more
memory, the same output):

    lake env lean --run ProofLangExport.lean <out> [--values] <Module> <decl>...
    lake env lean --run ProofLangExport.lean <out> [--values] <Module> --all

`--values` also exports definition bodies (the requested definitions', and
the small ones of the constants they mention). Theorem proofs are never
exported as terms (ProofLang keeps proofs as Lean text or cites the original).
`--all` exports every user-facing theorem and definition the module itself
declares (see `moduleDecls`).
-/
import Lean

open Lean

namespace ProofLangExport

def levelToJson : Level → Json
  | .zero => Json.mkObj [("k", "zero")]
  | .succ l => Json.mkObj [("k", "succ"), ("l", levelToJson l)]
  | .max a b => Json.mkObj [("k", "max"), ("a", levelToJson a), ("b", levelToJson b)]
  | .imax a b => Json.mkObj [("k", "imax"), ("a", levelToJson a), ("b", levelToJson b)]
  | .param n => Json.mkObj [("k", "param"), ("n", toJson n.toString)]
  | .mvar _ => Json.mkObj [("k", "mvar")]

def binderInfoName : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

/-- One node of an `Expr` as JSON, each of its parts as [part] gives it.
Metadata nodes are dropped (they carry no meaning). For `exprToJson` and
`compressedSize`. -/
def nodeToJson [Monad m] (part : Expr → m Json) : Expr → m Json
  | .bvar i => return Json.mkObj [("k", "bvar"), ("i", toJson i)]
  | .fvar _ => return Json.mkObj [("k", "fvar")]
  | .mvar _ => return Json.mkObj [("k", "mvar")]
  | .sort l => return Json.mkObj [("k", "sort"), ("l", levelToJson l)]
  | .const n ls =>
    return Json.mkObj [("k", "const"), ("n", toJson n.toString),
      ("ls", Json.arr (ls.map levelToJson).toArray)]
  | .app f a => return Json.mkObj [("k", "app"), ("f", ← part f), ("a", ← part a)]
  | .lam n t b bi =>
    return Json.mkObj [("k", "lam"), ("n", toJson n.toString), ("bi", toJson (binderInfoName bi)),
      ("t", ← part t), ("b", ← part b)]
  | .forallE n t b bi =>
    return Json.mkObj [("k", "pi"), ("n", toJson n.toString), ("bi", toJson (binderInfoName bi)),
      ("t", ← part t), ("b", ← part b)]
  | .letE n t v b _ =>
    return Json.mkObj [("k", "let"), ("n", toJson n.toString), ("t", ← part t),
      ("v", ← part v), ("b", ← part b)]
  | .lit (.natVal v) => return Json.mkObj [("k", "nat"), ("v", toJson (toString v))]
  | .lit (.strVal s) => return Json.mkObj [("k", "str"), ("v", toJson s)]
  | .mdata _ e => part e
  | .proj s i e =>
    return Json.mkObj [("k", "proj"), ("s", toJson s.toString), ("i", toJson i), ("e", ← part e)]

/-- The distinct parts of one `Expr` written so far, each after its own parts,
and where each is. Told apart by their binders' names too (`ExprStructEq`),
which the import keeps. For `exprToJson`. -/
structure SharedTerms where
  places : Std.HashMap ExprStructEq Nat := {}
  terms : Array Json := #[]

/-- Where [e] is among the parts written, written first if it is not. For
`exprToJson`. -/
partial def placeOf (e : Expr) : StateM SharedTerms Nat := do
  let e := e.consumeMData
  if let some place := (← get).places[ExprStructEq.mk e]? then return place
  let json ← nodeToJson (fun part => toJson <$> placeOf part) e
  modifyGet fun s => (s.terms.size,
    { places := s.places.insert ⟨e⟩ s.terms.size, terms := s.terms.push json })

/-- An `Expr` as JSON: its distinct parts, the last the whole, each naming its
own parts by their places in the list. Since ProofLang 0.156.0; before, a part
was written out wherever it occurred, and the terms of category theory repeat
theirs inside each other: `AlgebraicGeometry.Modules.Sheaf` took gigabytes, here
and in ProofLang. -/
def exprToJson (e : Expr) : Json :=
  let (_, shared) := (placeOf e).run {}
  Json.mkObj [("k", "shared"), ("terms", Json.arr shared.terms)]

/-- The length of [e] as compressed JSON with every part written out where it
occurs, without writing it: a node's own, and its parts', each measured once.
For `valueSize`. -/
partial def compressedSize (e : Expr) : StateM (Std.HashMap ExprStructEq Nat) Nat := do
  let e := e.consumeMData
  if let some size := (← get)[ExprStructEq.mk e]? then return size
  -- Each part written as `null`, and what it is longer than that by added.
  let measured (part : Expr) : StateT (Nat × Nat) (StateM (Std.HashMap ExprStructEq Nat)) Json := do
    let size ← liftM (compressedSize part)
    modify fun (parts, sizes) => (parts + 1, sizes + size)
    return Json.null
  let (json, parts, sizes) ← (nodeToJson measured e).run (0, 0)
  let size := json.compress.length + sizes - parts * Json.null.compress.length
  modify (·.insert ⟨e⟩ size)
  return size

def kindName : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

/-- The module that defines `n`, if it was imported. -/
def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

def rangeToJson (r : DeclarationRange) : Json :=
  Json.mkObj [("line", toJson r.pos.line), ("column", toJson r.pos.column),
    ("endLine", toJson r.endPos.line), ("endColumn", toJson r.endPos.column)]

/-- The class [type] concludes in, past its binders (`LinearOrder` of `∀ {α}
[DecidableEq α], LinearOrder α`), or none. An abbreviation of a class is that
class (since ProofLang 0.148.0: `GradedAlgebra 𝒜`, which is `GradedRing 𝒜`), as
it is to instance search; its value's λs are read past too. For
`declToJson`. -/
partial def classConclusion? (env : Environment) : Expr → Option Name
  | .forallE _ _ b _ => classConclusion? env b
  | .lam _ _ b _ => classConclusion? env b
  | .mdata _ e => classConclusion? env e
  | e => match e.getAppFn with
    | .const n _ =>
      if isClass env n then some n
      else match env.find? n with
        | some (.defnInfo d) =>
          if getReducibilityStatusCore env n == .reducible then
            classConclusion? env d.value
          else none
        | _ => none
    | _ => none

/-- Whether the theorem [value] proves a class by a lemma that is no instance
(since ProofLang 0.152.0): `ContinuousAffineMap.decompEquiv._proof_4 :
IsTopologicalAddGroup W`, which is
`IsTopologicalAddTorsor.to_isTopologicalAddGroup W Q`, given there by `haveI`.
Asked of a proof Lean itself set apart, for `declToJson`: most are what
instance search found, and it finds them again. -/
partial def provesByLemma (env : Environment) : Expr → Bool
  | .lam _ _ b _ => provesByLemma env b
  | .mdata _ e => provesByLemma env e
  | e => match e.getAppFn with
    | .const n _ => match env.find? n with
      | some (.thmInfo lemma) =>
        !n.isInternalDetail && !Meta.isInstanceCore env n
          && (classConclusion? env lemma.type).isSome
      | _ => false
    | _ => false

/-- The number of arguments of the constructor [name] of a structure, its
parameters and its fields, or none where it is no constructor of one, or of a
class: an instance is left to search. For `isStructureLiteral` and
`declToJson` (since ProofLang 0.154.0). -/
def structureArguments? (env : Environment) (name : Name) : Option Nat :=
  match env.find? name with
  | some (.ctorInfo c) =>
    if isStructure env c.induct && !isClass env c.induct then
      some (c.numParams + c.numFields)
    else none
  | _ => none

def declToJson (env : Environment) (withValue : Bool) (c : ConstantInfo) : Json :=
  let base : List (String × Json) := [
    ("name", toJson c.name.toString),
    ("kind", toJson (kindName c)),
    ("levelParams", toJson (c.levelParams.map (·.toString))),
    ("type", exprToJson c.type)]
  let value : List (String × Json) :=
    match c with
    | .defnInfo d => if withValue then [("value", exprToJson d.value)] else []
    | _ => []
  let module : List (String × Json) :=
    match moduleOf env c.name with
    | some m => [("module", toJson m.toString)]
    | none => []
  let range : List (String × Json) :=
    match declRangeExt.find? env c.name with
    | some r => [("range", rangeToJson r.range)]
    | none => []
  -- A reducible definition (`abbrev`): instance search sees through it,
  -- which a ProofLang definition's generated `def` would not. An
  -- irreducible one: Lean's unifier (and `rfl`) does not unfold it.
  -- Instance-reducible (since ProofLang 0.72.0): unfolded at instance
  -- transparency, as Lean's `whnfI` of a class projection at an instance
  -- does, though it is no `@[reducible]` definition. Instances have it,
  -- and some other definitions too (`Nat.add`, a class's parent
  -- projection). Not `implicitReducible`: unfolded only above instance
  -- transparency, opaque to instance search.
  let reducibility : List (String × Json) :=
    match c with
    | .defnInfo _ =>
      match getReducibilityStatusCore env c.name with
      | .reducible => [("reducible", toJson true)]
      | .irreducible => [("irreducible", toJson true)]
      | .instanceReducible => [("instanceReducible", toJson true)]
      | _ => []
    | _ => []
  -- A structure's projection function (since ProofLang 0.85.0, `PLift.down`):
  -- its constructor, the structure's parameter count, and the field's index
  -- (from 0), so the importer can say so (`projects field 1 of PLiftUp`)
  -- and ProofLang's checker reduces it at its constructor, as Lean's does.
  -- Not a class's: those reduce at instances, which the importer handles.
  let projection : List (String × Json) :=
    match env.getProjectionFnInfo? c.name with
    | some p =>
      if p.fromClass then []
      else [("projection", Json.mkObj [
        ("constructor", toJson p.ctorName.toString),
        ("params", toJson p.numParams),
        ("field", toJson p.i)])]
    | none => []
  -- A definition that builds a class's instance but is not registered as one
  -- (since ProofLang 0.129.0, `IsSimpleOrder.linearOrder`, "not an instance
  -- to prevent loops"): instance search does not find it, so ProofLang must
  -- state it. Nor is every projection of a class one (since 0.145.0):
  -- `Preorder.toLE` is, `RCLike.toPartialOrder` only where the scope
  -- `ComplexOrder` is open, which the generated Lean does not do. Nor every
  -- one of another structure (since 0.151.0): `Algebra.Generators.algebra`,
  -- at the generators a presentation gives. A theorem
  -- too (since 0.137.0), of a class that is a proposition:
  -- `SMulCommClass.symm`, which `LinearEquiv.smul_refl` gives by `letI`. Not
  -- a proof Lean itself set apart (`piFinTwoEquiv._proof_2 : NeZero 2`):
  -- search finds another, and any two are equal; but for one by a lemma that
  -- is no instance (since 0.152.0, `provesByLemma`).
  let setApart : Bool :=
    match c with
    | .thmInfo t => t.name.isInternalDetail && !provesByLemma env t.value
    | _ => false
  let unregistered : List (String × Json) :=
    match c with
    | .defnInfo _ | .thmInfo _ =>
      if !setApart && (classConclusion? env c.type).isSome
          && !Meta.isInstanceCore env c.name then
        [("unregisteredInstance", toJson true)]
      else []
    | _ => []
  -- How many arguments a structure's constructor takes (since ProofLang
  -- 0.154.0), so the importer knows one that is written out.
  let arguments : List (String × Json) :=
    match structureArguments? env c.name with
    | some n => [("structureArguments", toJson n)]
    | none => []
  Json.mkObj (base ++ value ++ module ++ range ++ reducibility ++ projection
    ++ unregistered ++ arguments)

/-- The largest value (in compressed JSON characters) exported for a
constant the requested declarations mention: small definitions such as
`Function.RightInverse` or `OrderDual`, which the importer may give their
externs as unfoldings; a large body is no unfolding a statement needs, and
would only grow the export. -/
def maxConstantValueSize : Nat := 3000

/-- The largest value exported for a structure written out
(`isStructureLiteral`, since ProofLang 0.100.0): its types and functions
are spelled at every use, so the JSON of even a small one
(`Equiv.sigmaEquivProd`) passes `maxConstantValueSize`. 80000 since ProofLang
0.145.0, from 20000, for functors between functor categories; 300000 since
0.149.0, for equivalences between comma categories (`Comma.mapLeftIso`). -/
def maxStructureLiteralSize : Nat := 300000

/-- The largest value exported for any other definition of category theory
(`isOfCategoryTheory`, since ProofLang 0.149.0): each arrow, functor and
composition names its categories and their instances, so `Fork.ι t`, which is
`t.π.app zero`, already passes `maxConstantValueSize`. 60000 since ProofLang
0.155.0, from 30000, for a kernel's universal property in the opposite category
(`KernelFork.IsLimit.ofιOp`), which the homology data there is made of. -/
def maxCategoryValueSize : Nat := 60000

/-- The first name components of what Mathlib builds from categories: category
theory itself, and since ProofLang 0.154.0 what is stated in its terms (since
0.157.0 representations and the homology of groups too). The importer's
`_categoryRoots` (`lean_to_ir.dart`) lists the same. For `isOfCategoryTheory`. -/
def categoryRoots : List Name := [
  `CategoryTheory,
  `AlgebraicGeometry,
  `TopCat,
  `HomologicalComplex,
  `ChainComplex,
  `CochainComplex,
  `Rep,
  `Representation,
  `groupHomology,
  `groupCohomology]

/-- Whether [name] is one of Mathlib's category theory, or of what it states in
terms of it (`categoryRoots`). For `givesCategoryStructure` and
`isStructureLiteral`. -/
def isOfCategoryTheory (name : Name) : Bool :=
  categoryRoots.contains name.getRoot

/-- Whether [type] concludes in a functor `C ⥤ D`, past its binders. For
`givesCategoryStructure`. -/
partial def concludesInFunctor : Expr → Bool
  | .forallE _ _ b _ => concludesInFunctor b
  | .mdata _ e => concludesInFunctor e
  | e => e.isAppOfArity `CategoryTheory.Functor 4

/-- Whether [d] is a definition of category theory, or since ProofLang 0.154.0
a functor defined elsewhere (`TopologicalSpace.Opens.map`,
`Monotone.functor`): what is applied to one is read through its value. For
`exportedValue` and `main`'s closure. -/
def givesCategoryStructure (d : DefinitionVal) : Bool :=
  isOfCategoryTheory d.name || concludesInFunctor d.type

/-- [e] under its leading λs (their bound variables left loose): the body
whose head `isStructureLiteral` reads. -/
partial def lambdaBody : Expr → Expr
  | .lam _ _ b _ => lambdaBody b
  | e => e

/-- The constructors whose structures `isStructureLiteral` exports written
out, each with its number of arguments: an equivalence, and since ProofLang
0.144.0 those of category theory (equivalences, adjunctions, limits and arrows
of cones and comma objects since 0.145.0; monoid objects, and the arrows of
these and of lax monoidal functors, since 0.147.0; these functors themselves,
and a type with its structure, since 0.149.0; a module as an object of its
category, since 0.152.0), and since 0.158.0 a partially defined linear map and a
series in a relation, since 0.159.0 a first-order language and a dependent
pair. The importer's
`_structureLiterals` (`lean_to_ir.dart`) lists the same. Spelled as plain
names: this file imports no Mathlib, so the quoted ``Equiv.mk would not
resolve. -/
def structureLiterals : List (Name × Nat) := [
  (`Equiv.mk, 6),
  (`CategoryTheory.Functor.mk, 8),
  (`CategoryTheory.NatTrans.mk, 8),
  (`CategoryTheory.Iso.mk, 8),
  (`CategoryTheory.Limits.Cone.mk, 7),
  (`CategoryTheory.Limits.Cocone.mk, 7),
  (`CategoryTheory.Comma.mk, 11),
  (`CategoryTheory.Equivalence.mk', 9),
  (`CategoryTheory.Adjunction.mk, 10),
  (`CategoryTheory.Limits.IsLimit.mk, 9),
  (`CategoryTheory.Limits.IsColimit.mk, 9),
  (`CategoryTheory.Limits.LimitCone.mk, 7),
  (`CategoryTheory.Limits.ColimitCocone.mk, 7),
  (`CategoryTheory.Limits.ConeMorphism.mk, 9),
  (`CategoryTheory.Limits.CoconeMorphism.mk, 9),
  (`CategoryTheory.CommaMorphism.mk, 13),
  (`CategoryTheory.Mon.mk, 5),
  (`CategoryTheory.AddMon.mk, 5),
  (`CategoryTheory.Mon.Hom.mk, 7),
  (`CategoryTheory.AddMon.Hom.mk, 7),
  (`CategoryTheory.LaxMonoidalFunctor.Hom.mk, 10),
  (`CategoryTheory.LaxMonoidalFunctor.mk, 8),
  (`CategoryTheory.Bundled.mk, 3),
  (`ModuleCat._mkInternal, 5),
  (`SemimoduleCat._mkInternal, 5),
  (`Rep._mkInternal, 8),
  (`LinearPMap.mk, 13),
  (`RelSeries.mk, 5),
  (`FirstOrder.Language.mk, 2),
  (`Sigma.mk, 4)]

/-- Whether [d]'s value is a structure written out: one of
`structureLiterals`, or since ProofLang 0.154.0 any structure of category
theory's (`ShortComplex.mk`), applied to all its arguments, under the
definition's λs
(`Equiv.sigmaEquivProd`, since ProofLang 0.100.0; `CategoryTheory.Functor.op`,
since 0.144.0). Lean abstracts the proofs among them into auxiliary theorems
(`…._proof_1`), so the value is its functions; the importer gives its extern
that unfolding, through which ProofLang's checker reduces what is applied to
it (`⇑(Equiv.sigmaEquivProd α β) a` is `(a.1, a.2)`, `F.op.obj X` is
`op (F.obj (unop X))`), as Lean's `rfl` does. For `exportedValue` and
`main`'s closure. -/
def isStructureLiteral (env : Environment) (d : DefinitionVal) : Bool :=
  let body := lambdaBody d.value
  match body.getAppFn with
  | .const name _ =>
    structureLiterals.any (fun (constructor, arity) =>
        name == constructor && body.getAppNumArgs == arity)
      || (isOfCategoryTheory name
        && structureArguments? env name == some body.getAppNumArgs)
  | _ => false

/-- The largest value exported for an abbreviation of a type
(`isTypeAbbreviation`, since ProofLang 0.146.0): `LinearMap.BilinMap R M N`'s
`M →ₗ[R] M →ₗ[R] N` spells the instances of each arrow, and passes
`maxConstantValueSize`. -/
def maxTypeAbbreviationSize : Nat := 40000

/-- Whether [type] concludes in a `Type u` or `Sort u`, past its binders. For
`isTypeAbbreviation`. -/
partial def concludesInType : Expr → Bool
  | .forallE _ _ b _ => concludesInType b
  | .mdata _ e => concludesInType e
  | .sort l => !l.isZero
  | _ => false

/-- Whether [value], past its parameters, is a function type, or since ProofLang
0.153.0 a subtype. For `isTypeAbbreviation`. -/
partial def isFunctionTypeOrSubtype : Expr → Bool
  | .lam _ _ b _ => isFunctionTypeOrSubtype b
  | .mdata _ e => isFunctionTypeOrSubtype e
  | .forallE .. => true
  | e => e.isAppOfArity ``Subtype 2

/-- Whether [d] is an `abbrev` of a type (`LinearMap.BilinMap`, since ProofLang
0.146.0): Lean's elaborator sees through one everywhere, so a statement may
use a bilinear map as the linear map it is, which reads back only through the
unfolding of its extern. Since 0.151.0 also any definition of a function type
(`FormalMultilinearSeries 𝕜 E F` is `∀ n, E [×n]→L[𝕜] F`): Lean unfolds one to
apply its elements (`p n`). Since 0.153.0 also any of a subtype
(`NumberField.InfinitePlace K` is `{w // ∃ φ, place φ = w}`), whose elements
`Subtype.val` takes. For `exportedValue`. -/
def isTypeAbbreviation (env : Environment) (d : DefinitionVal) : Bool :=
  concludesInType d.type
    && (getReducibilityStatusCore env d.name == .reducible
      || isFunctionTypeOrSubtype d.value)

/-- Whether a mentioned definition's value of [size] JSON characters is
exported with it: at most `maxConstantValueSize`, or `maxStructureLiteralSize`
for a structure written out (`isStructureLiteral`),
`maxTypeAbbreviationSize` for an abbreviation of a type
(`isTypeAbbreviation`) and `maxCategoryValueSize` for a definition of category
theory (`givesCategoryStructure`). The size is the
caller's, computed once.
For `constantToJson` and `main`'s closure, which exports the constants
such a value mentions. -/
def exportedValue (env : Environment) (d : DefinitionVal) (size : Nat) : Bool :=
  size ≤ maxConstantValueSize
    || (isStructureLiteral env d && size ≤ maxStructureLiteralSize)
    || (isTypeAbbreviation env d && size ≤ maxTypeAbbreviationSize)
    || (givesCategoryStructure d && size ≤ maxCategoryValueSize)

/-- [d]'s value's size, in compressed JSON characters with every part written
out where it occurs: what `exportedValue` bounds. -/
def valueSize (d : DefinitionVal) : Nat :=
  (compressedSize d.value).run' {}

/-- A mentioned constant as JSON: with its value when [withValue] and it
is a definition whose value `exportedValue` admits (since ProofLang
0.65.0; never before). -/
def constantToJson (env : Environment) (withValue : Bool) (c : ConstantInfo) : Json :=
  let small :=
    match c with
    | .defnInfo d => withValue && exportedValue env d (valueSize d)
    | _ => false
  declToJson env small c

/-- [e] with each `Nat.succ k` as `k + 1` and `Nat.zero` as `0`, the
successor patterns ProofLang's `match` writes. For `equationArms`'s
patterns (Lean's equation lemmas state `Nat.iterate op k.succ x`). -/
partial def succToAdd (e : Expr) : Expr :=
  e.replace fun t =>
    if t.isAppOfArity ``Nat.succ 1 then
      some (mkNatAdd (succToAdd t.appArg!) (mkNatLit 1))
    else if t.isConstOf ``Nat.zero then some (mkNatLit 0)
    else none

/-- Since ProofLang 0.88.0: a structurally recursive definition's equation
lemmas (`Nat.iterate.eq_1 : op^[0] x = x`, `eq_2 : op^[k.succ] x = op^[k]
(op x)`) as the arms of a `match` over its parameters, so the importer can
give its extern a recursive unfolding (`unfolds to match n: 0 ↦ x; k + 1 ↦
…`), which ProofLang's checker reduces at a numeral as Lean's does.

The *discriminants* are the parameters some equation does not take as a
plain variable (`n`). Every other parameter must be a distinct variable in
each equation, which stands for it; an arm's own variables are the rest
(`k`). Each pattern and body is exported closed, `λ params vars, e`, with
`vars` the arm's variable count. None for a definition that is not
structurally recursive (no `_sunfold`), or whose equations do not have that
shape (one applied short of its parameters). -/
def equationArms (c : ConstantInfo) : MetaM (Option Json) := open Meta in do
  let .defnInfo d := c | return none
  unless (← getEnv).contains (c.name.str "_sunfold") do return none
  let some eqns ← getEqnsFor? c.name | return none
  forallTelescope d.type fun xs _ => do
    -- The discriminants: positions where some equation's left-hand side
    -- has no variable of its own (a pattern, or a variable seen before).
    let mut discriminants : Array Nat := #[]
    for eqn in eqns do
      let ty := (← getConstInfo eqn).type
      let some ds ← forallTelescope ty fun ys body => do
          let some (_, lhs, _) := body.eq? | return none
          let args := lhs.getAppArgs
          if !lhs.isAppOf c.name || args.size != xs.size then return none
          let mut seen : Array Expr := #[]
          let mut ds : Array Nat := #[]
          for i in [0:args.size] do
            let a := args[i]!
            if a.isFVar && ys.contains a && !seen.contains a then seen := seen.push a
            else ds := ds.push i
          return some ds
        | return none
      for i in ds do
        if !discriminants.contains i then discriminants := discriminants.push i
    discriminants := discriminants.qsort (· < ·)
    let mut arms : Array Json := #[]
    for eqn in eqns do
      let ty := (← getConstInfo eqn).type
      let some arm ← forallTelescope ty fun ys body => do
          let some (_, lhs, rhs) := body.eq? | return none
          let args := lhs.getAppArgs
          -- Each other parameter's variable, replaced by the parameter.
          let mut from_ : Array Expr := #[]
          let mut to : Array Expr := #[]
          for i in [0:args.size] do
            if discriminants.contains i then continue
            let a := args[i]!
            if !a.isFVar || from_.contains a then return none
            from_ := from_.push a
            to := to.push xs[i]!
          let vars := ys.filter (!from_.contains ·)
          let close (e : Expr) : MetaM Expr := do
            let inner ← mkLambdaFVars vars e
            mkLambdaFVars xs (inner.replaceFVars from_ to)
          let patterns ← discriminants.mapM fun i => close (succToAdd args[i]!)
          let body ← close rhs
          return some (Json.mkObj [
            ("vars", toJson vars.size),
            ("patterns", Json.arr (patterns.map exprToJson)),
            ("body", exprToJson body)])
        | return none
      arms := arms.push arm
    return some (Json.mkObj [
      ("discriminants", toJson discriminants),
      ("arms", Json.arr arms)])

/-- [x] run against [env] (for `equationArms` of [name], which needs
`MetaM`); none when it throws, so one definition's equations never stop the
export. The error goes to stderr, so a failure every definition meets (a
toolchain change) is seen, not just a smaller import. -/
def runMeta (env : Environment) (name : Name) (x : MetaM (Option Json)) :
    IO (Option Json) := do
  try
    -- Heartbeats counted from now (since ProofLang 0.114.0): the context's
    -- default start, 0, counts the whole export's, timing a late
    -- declaration's equations out.
    let (a, _, _) ← x.toIO
      { fileName := "<ProofLangExport>", fileMap := default,
        initHeartbeats := ← IO.getNumHeartbeats } { env }
    return a
  catch e =>
    IO.eprintln s!"ProofLangExport: no equations for {name}: {e}"
    return none

/-- Whether [e] is a kernel projection (`s.1`, `h.1`): read by
[withProjectionsAsApps]. -/
def isKernelProjection : Expr → Bool
  | .proj .. => true
  | _ => false

/-- [h]'s field [i] of structure [n] as an application of its projection
function, for [withProjectionsAsApps]: a proof of `∃` (`Exists`, no
structure) through Mathlib's `Exists.fst` / `Exists.snd` (`Mathlib.Logic.Basic`,
not Lean core's: named at run time, in the module's environment), a
structure through its own projection (`Sigma.fst`, by `mkProjection`).
None for anything else (the projection is kept). -/
def projectionAsApp (n : Name) (i : Nat) (h : Expr) : MetaM (Option Expr) :=
  open Meta in do
  if n == ``Exists then
    match i with
    | 0 => return some (← mkAppM `Exists.fst #[h])
    | 1 => return some (← mkAppM `Exists.snd #[h])
    | _ => return none
  match getStructureInfo? (← getEnv) n with
  | some info =>
    match info.fieldNames[i]? with
    | some field => return some (← mkProjection h field)
    | none => return none
  | none => return none

/-- [term], a part of the constant [name], with each kernel projection in it
written as an application of the projection's function; as it is where that
fails. For [withProjectionsAsApps]. -/
def projectionsAsApps (env : Environment) (name : Name) (term : Expr) :
    IO Expr := do
  unless (term.find? isKernelProjection).isSome do return term
  let rewrite : MetaM Expr := open Meta in
    transform term (post := fun e => do
      match e with
      | .proj n i h =>
        -- Each projection on its own: one that does not rewrite (its
        -- function unknown to the module, its type no structure's) is
        -- kept, and the others are still rewritten.
        try
          match ← projectionAsApp n i h with
          | some app => return .done app
          | none => return .continue
        catch err =>
          IO.eprintln s!"ProofLangExport: {name}'s kernel projection kept: {← err.toMessageData.toString}"
          return .continue
      | _ => return .continue)
  try
    -- Heartbeats counted from now: the context's default start, 0, would
    -- count the whole export's, timing a late declaration out.
    let (t, _, _) ← rewrite.toIO
      { fileName := "<ProofLangExport>", fileMap := default,
        initHeartbeats := ← IO.getNumHeartbeats } { env }
    return t
  catch e =>
    IO.eprintln s!"ProofLangExport: {name}'s kernel projections kept: {e}"
    return term

/-- [c] with each kernel projection in its type written as an application of
the projection's function (since ProofLang 0.114.0): `Exists.fst h`,
`Sigma.fst s`. Lean elaborates `h.1` inside a λ to a kernel projection
(`Equiv.setSubtypeComm_apply`'s subtype proof `fun _ h ↦ h.1`, at `h : x ∈
{a | ∃ h : p a, q a h}`; `Equiv.sigmaSigmaSubtype_apply`'s `fun s ↦ p
⟨s.1, s.2.1⟩`), which the importer refuses, reading projections only as
applications of their functions. It could not rewrite them itself: the
projection function's implicit arguments come from the projected term's
type, here an `∃` only once the membership unfolds. Lean's `mkAppM` and
`mkProjection` unfold it and solve them; the application is the
projection's own definition (a match on, or kernel projection of, its
argument), so the two are definitionally equal. Used in `main` on each
requested declaration before it is exported; where the rewrite fails, [c]
is exported as it was (the projection then refused, as before).

Since ProofLang 0.155.0 also in the value of a definition of category theory
(`givesCategoryStructure`): `LeftHomologyData.unop` takes the first field of an
opposite object so. Not in a projection function's own value, which is one. -/
def withProjectionsAsApps (env : Environment) (c : ConstantInfo) :
    IO ConstantInfo := do
  let t ← projectionsAsApps env c.name c.type
  match c with
  | .thmInfo v => return .thmInfo { v with type := t }
  | .defnInfo v =>
    let value ←
      if givesCategoryStructure v && !env.isProjectionFn v.name then
        projectionsAsApps env v.name v.value
      else pure v.value
    return .defnInfo { v with type := t, value }
  | .axiomInfo v => return .axiomInfo { v with type := t }
  | .opaqueInfo v => return .opaqueInfo { v with type := t }
  | other => return other

/-- Whether [n] is generated by Lean rather than written by an author:
internal names (`_private`, `match_`, `proof_`, …), equation lemmas
(`eq_1`, `eq_def`), and instances (`instFoo`). -/
def isGenerated (n : Name) : Bool :=
  n.isInternalDetail ||
    -- Auxiliary declarations of a `match` (`f.match_1.congr_eq_1`).
    n.components.any (fun c => c.toString.startsWith "match_") ||
    match n with
    | .str _ s =>
      -- Equation lemmas are exactly `eq_<digits>`, `eq_def`, `eq_unfold`:
      -- a theorem like `Nat.eq_of_mul_eq_mul_left` is not generated.
      (s.startsWith "eq_" && (s.drop 3).all Char.isDigit && s.length > 3) ||
        s == "eq_def" || s == "eq_unfold" ||
        -- Instances are named `inst` + an uppercase letter (`instAddNat`),
        -- unlike a theorem such as `instance_comm`.
        (s.startsWith "inst" && ((s.drop 4).front.isUpper)) ||
        s.startsWith "_" ||
        -- Functional induction/cases principles Lean derives from a
        -- definition (`f.induct`, `f.induct_unfolding`, `f.fun_cases`).
        s == "induct" || s == "induct_unfolding" || s == "fun_cases" ||
        s == "mutual_induct" ||
        -- Since ProofLang 0.73.0: a structure's or inductive's derived
        -- `noConfusion` machinery and constructor index, and the
        -- congruence lemmas `simp` derives (`Function.update.congr_simp`,
        -- `hcongr_6`). None is written by an author; each was reported as
        -- not imported.
        s == "noConfusion" || s == "noConfusionType" || s == "ctorIdx" ||
        -- Exactly `hcongr_<digits>`, as for `eq_<digits>`: an author's
        -- `Foo.hcongr_left` is kept.
        s == "congr_simp" ||
        (s.startsWith "hcongr_" && (s.drop 7).all Char.isDigit && s.length > 7)
    | _ => true

/-- Since ProofLang 0.76.0: whether [n] is an eliminator Lean derives from
an inductive type (`Equiv.casesOn`, `Relation.ReflGen.recOn`) or its
structural-recursion machinery (`below`, `brecOn`), each reported as not
imported before (an eliminator's motive is not inferred). Only under an
inductive type: an author's `Multiset.recOn` (`Multiset` is a definition)
is kept, as `--all` must import or report it. -/
def isDerivedEliminator (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p s =>
    (s == "casesOn" || s == "recOn" || s == "brecOn" ||
        s == "binductionOn" || s == "below" || s == "ibelow") &&
      (match env.find? p with
       | some (.inductInfo _) => true
       | _ => false)
  | _ => false

/-- Whether [c] is a metaprogramming object (notation, macros, parsers:
`Nat.term_!` has type `Lean.ParserDescr`), not mathematics. -/
def isMeta (c : ConstantInfo) : Bool :=
  match c.type.getAppFn with
  | .const n _ => (`Lean).isPrefixOf n
  | _ => false

/-- The theorems and definitions module [m] itself declares (not the ones
it imports), sorted by name, without generated declarations. -/
def moduleDecls (env : Environment) (m : Name) : Array Name := Id.run do
  let some idx := env.getModuleIdx? m | return #[]
  let mut out : Array Name := #[]
  for (n, c) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n != some idx || isGenerated n ||
        isDerivedEliminator env n then continue
    -- A `meta def` (since ProofLang 0.147.0) builds Lean's own syntax, whatever
    -- its type (`Matrix.mkLiteralQ`, which quotes a matrix).
    if c.isUnsafe || isMeta c || isMarkedMeta env n then continue
    match c with
    | .thmInfo _ | .defnInfo _ => out := out.push n
    | _ => pure ()
  return out.qsort (·.toString < ·.toString)

/-- Writes the export of a module of [env] to the file [out], as JSON. [args] is
`[--values] <Module> <decl>...` or `[--values] <Module> --all`.

[env] is the environment of the Lean file that calls this, which imports the
module (since ProofLang 0.150.1, `lib/src/process/lean_script.dart`): `main`,
which loads the module beside the `Lean` this file imports, takes 2 GB where
that takes 0.3 GB. -/
def exportTo (env : Environment) (out : System.FilePath) (args : List String) :
    IO Unit := do
  let withValues := args.contains "--values"
  match args.filter (· != "--values") with
  | modName :: requested =>
    let declNames :=
      if requested == ["--all"] then
        (moduleDecls env modName.toName).toList.map (·.toString)
      else requested
    let mut decls : Array Json := #[]
    let mut used : Std.HashSet Name := {}
    for d in declNames do
      match env.find? d.toName with
      | none =>
        throw (IO.userError s!"unknown declaration: {d}")
      | some c =>
        let c ← withProjectionsAsApps env c
        let mut j := declToJson env withValues c
        -- A requested definition's equations too (since ProofLang 0.88.0):
        -- one whose body does not convert is imported as an extern
        -- (`Nat.iterate`, in `--all` of its own module).
        if withValues then
          if let some arms ← runMeta env c.name (equationArms c) then
            j := j.setObjValAs! "equations" arms
        decls := decls.push j
        for n in c.type.getUsedConstants do used := used.insert n
        if withValues then
          if let .defnInfo v := c then
            for n in v.value.getUsedConstants do used := used.insert n
    -- A constant they mention, its value as `withProjectionsAsApps` writes a
    -- definition's of category theory (since ProofLang 0.155.0); its type, and
    -- any other constant, as before.
    let mentioned (c : ConstantInfo) : IO ConstantInfo :=
      match c with
      | .defnInfo d =>
        if withValues && givesCategoryStructure d then do
          match ← withProjectionsAsApps env c with
          | .defnInfo v => return .defnInfo { d with value := v.value }
          | _ => return c
        else return c
      | _ => return c
    -- Close over the constants' own types (`Max.max` mentions the class
    -- `Max`), so every extern the importer creates has its type available.
    let mut work := used.toArray
    while !work.isEmpty do
      let n := work.back!
      work := work.pop
      if let some c := env.find? n then
        let c ← mentioned c
        -- With `--values`, a small reducible definition's value too (since
        -- ProofLang 0.73.0): the importer inlines such an abbreviation
        -- where an unfolding meets it (`DecidableLE`'s `DecidableRel`), so
        -- what its value mentions must be exported as well.
        -- So is a structure written out's (since ProofLang 0.100.0,
        -- `isStructureLiteral`): its extern's unfolding mentions `Equiv.mk`
        -- and its auxiliary proofs (`Equiv.sigmaEquivProd._proof_1`).
        let valueConstants : Array Name :=
          match c with
          | .defnInfo d =>
            -- Serialized (to measure it) only for a reducible definition
            -- or a literal, and once. Any of category theory's too (since
            -- ProofLang 0.149.0): `coyoneda` is `yoneda.flip`, and its
            -- unfolding needs `Functor.flip`.
            if withValues &&
                (getReducibilityStatusCore env n == .reducible
                  || isStructureLiteral env d
                  || givesCategoryStructure d) &&
                exportedValue env d (valueSize d) then
              d.value.getUsedConstants
            else #[]
          | _ => #[]
        for m in c.type.getUsedConstants ++ valueConstants do
          if !used.contains m then
            used := used.insert m
            work := work.push m
    -- The constants the exported declarations mention, with their types
    -- (and, with `--values`, small definitions' values): what the importer
    -- turns into `extern` declarations.
    let mut constants : Array Json := #[]
    let sorted := used.toArray.qsort (·.toString < ·.toString)
    for n in sorted do
      if let some c := env.find? n then
        let c ← mentioned c
        let mut j := constantToJson env withValues c
        -- With `--values`, a structurally recursive definition's equations
        -- too (since ProofLang 0.88.0), whatever its value's size: its
        -- compiled value (`brecOn`) is no unfolding the importer converts.
        if withValues then
          if let some arms ← runMeta env c.name (equationArms c) then
            j := j.setObjValAs! "equations" arms
        constants := constants.push j
    IO.FS.writeFile out (Json.mkObj [
      ("version", toJson (1 : Nat)),
      ("module", toJson modName),
      ("declarations", Json.arr decls),
      ("constants", Json.arr constants)]).compress
  | [] => throw (IO.userError "no module to export")

end ProofLangExport

-- For a module that cannot be imported beside `Lean` (`exportTo`), and by hand.
-- `unsafe` (since ProofLang 0.88.0) for `enableInitializersExecution`.
unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | out :: rest =>
    let some modName := rest.find? (· != "--values")
      | IO.eprintln "no module to export"
        return 64
    initSearchPath (← findSysroot)
    -- The environment extensions' state too (since ProofLang 0.88.0):
    -- generating equation lemmas (`equationArms`) reads the matchers'. Loading
    -- it needs the initializers.
    enableInitializersExecution
    let env ← importModules #[{ module := modName.toName }] {} (trustLevel := 1024)
      (loadExts := true)
    ProofLangExport.exportTo env out rest
    return 0
  | [] =>
    IO.eprintln "usage: lean --run ProofLangExport.lean <out> [--values] <Module> <decl>..."
    return 64
