/-
Copyright © 2026 Graciliano M. P. All rights reserved.
This code is governed by the Apache License, Version 2.0.
Please refer to the LICENSE and AUTHORS files for details.

ProofLang's Lean-side exporter (`doc/lean_backend.md` §6.1).

Loads a compiled Lean module and prints declarations as JSON, with their
types as elaborated `Expr` trees. ProofLang imports from these trees rather
than parsing Lean source: Lean's syntax is extensible (Mathlib defines new
notation constantly), but every declaration ends up as an `Expr`.

Usage, inside a Lake workspace that can import the module:

    lake env lean --run ProofLangExport.lean [--values] <Module> <decl>...
    lake env lean --run ProofLangExport.lean [--values] <Module> --all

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

/-- An `Expr` as JSON. Metadata nodes are dropped (they carry no meaning). -/
partial def exprToJson : Expr → Json
  | .bvar i => Json.mkObj [("k", "bvar"), ("i", toJson i)]
  | .fvar _ => Json.mkObj [("k", "fvar")]
  | .mvar _ => Json.mkObj [("k", "mvar")]
  | .sort l => Json.mkObj [("k", "sort"), ("l", levelToJson l)]
  | .const n ls =>
    Json.mkObj [("k", "const"), ("n", toJson n.toString),
      ("ls", Json.arr (ls.map levelToJson).toArray)]
  | .app f a => Json.mkObj [("k", "app"), ("f", exprToJson f), ("a", exprToJson a)]
  | .lam n t b bi =>
    Json.mkObj [("k", "lam"), ("n", toJson n.toString), ("bi", toJson (binderInfoName bi)),
      ("t", exprToJson t), ("b", exprToJson b)]
  | .forallE n t b bi =>
    Json.mkObj [("k", "pi"), ("n", toJson n.toString), ("bi", toJson (binderInfoName bi)),
      ("t", exprToJson t), ("b", exprToJson b)]
  | .letE n t v b _ =>
    Json.mkObj [("k", "let"), ("n", toJson n.toString), ("t", exprToJson t),
      ("v", exprToJson v), ("b", exprToJson b)]
  | .lit (.natVal v) => Json.mkObj [("k", "nat"), ("v", toJson (toString v))]
  | .lit (.strVal s) => Json.mkObj [("k", "str"), ("v", toJson s)]
  | .mdata _ e => exprToJson e
  | .proj s i e =>
    Json.mkObj [("k", "proj"), ("s", toJson s.toString), ("i", toJson i), ("e", exprToJson e)]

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
  Json.mkObj (base ++ value ++ module ++ range ++ reducibility ++ projection)

/-- The largest value (in compressed JSON characters) exported for a
constant the requested declarations mention: small definitions such as
`Function.RightInverse` or `OrderDual`, which the importer may give their
externs as unfoldings; a large body is no unfolding a statement needs, and
would only grow the export. -/
def maxConstantValueSize : Nat := 3000

/-- A mentioned constant as JSON: with its value when [withValue] and it
is a definition whose value is at most `maxConstantValueSize` characters
(since ProofLang 0.65.0; never before). -/
def constantToJson (env : Environment) (withValue : Bool) (c : ConstantInfo) : Json :=
  let small :=
    match c with
    | .defnInfo d => withValue && (exprToJson d.value).compress.length ≤ maxConstantValueSize
    | _ => false
  declToJson env small c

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
    if c.isUnsafe || isMeta c then continue
    match c with
    | .thmInfo _ | .defnInfo _ => out := out.push n
    | _ => pure ()
  return out.qsort (·.toString < ·.toString)

end ProofLangExport

open ProofLangExport in
def main (args : List String) : IO UInt32 := do
  let withValues := args.contains "--values"
  match args.filter (· != "--values") with
  | modName :: requested =>
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := modName.toName }] {} (trustLevel := 1024)
    let declNames :=
      if requested == ["--all"] then
        (moduleDecls env modName.toName).toList.map (·.toString)
      else requested
    let mut decls : Array Json := #[]
    let mut used : Std.HashSet Name := {}
    for d in declNames do
      match env.find? d.toName with
      | none =>
        IO.eprintln s!"unknown declaration: {d}"
        return 1
      | some c =>
        decls := decls.push (declToJson env withValues c)
        for n in c.type.getUsedConstants do used := used.insert n
        if withValues then
          if let .defnInfo v := c then
            for n in v.value.getUsedConstants do used := used.insert n
    -- Close over the constants' own types (`Max.max` mentions the class
    -- `Max`), so every extern the importer creates has its type available.
    let mut work := used.toArray
    while !work.isEmpty do
      let n := work.back!
      work := work.pop
      if let some c := env.find? n then
        -- With `--values`, a small reducible definition's value too (since
        -- ProofLang 0.73.0): the importer inlines such an abbreviation
        -- where an unfolding meets it (`DecidableLE`'s `DecidableRel`), so
        -- what its value mentions must be exported as well.
        let valueConstants : Array Name :=
          match c with
          | .defnInfo d =>
            if withValues && getReducibilityStatusCore env n == .reducible &&
                (exprToJson d.value).compress.length ≤ maxConstantValueSize then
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
        constants := constants.push (constantToJson env withValues c)
    IO.println (Json.mkObj [
      ("version", toJson (1 : Nat)),
      ("module", toJson modName),
      ("declarations", Json.arr decls),
      ("constants", Json.arr constants)]).compress
    return 0
  | [] =>
    IO.eprintln "usage: lean --run ProofLangExport.lean [--values] <Module> <decl>..."
    return 64
