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

`--values` also exports definition bodies. Theorem proofs are never
exported as terms (ProofLang keeps proofs as Lean text or cites the original).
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
  Json.mkObj (base ++ value ++ module ++ range)

end ProofLangExport

open ProofLangExport in
def main (args : List String) : IO UInt32 := do
  let withValues := args.contains "--values"
  match args.filter (· != "--values") with
  | modName :: declNames =>
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := modName.toName }] {} (trustLevel := 1024)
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
    -- The constants the exported declarations mention, with their types:
    -- what the importer turns into `extern` declarations.
    let mut constants : Array Json := #[]
    let sorted := used.toArray.qsort (·.toString < ·.toString)
    for n in sorted do
      if let some c := env.find? n then
        constants := constants.push (declToJson env false c)
    IO.println (Json.mkObj [
      ("version", toJson (1 : Nat)),
      ("module", toJson modName),
      ("declarations", Json.arr decls),
      ("constants", Json.arr constants)]).compress
    return 0
  | [] =>
    IO.eprintln "usage: lean --run ProofLangExport.lean [--values] <Module> <decl>..."
    return 64
