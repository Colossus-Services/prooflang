/-
Copyright © 2026 Graciliano M. P. All rights reserved.
This code is governed by the Apache License, Version 2.0.
Please refer to the LICENSE and AUTHORS files for details.

ProofLang's certificate exporter (`doc/independent_verification.md`).

Loads compiled Lean modules and writes the given declarations *and every
constant they depend on* (types, values, constructors, recursors: the full
closure, down to `Init`) as a ProofLang certificate. ProofLang's own kernel
(`lib/src/kernel/`) re-checks a certificate without Lean, so it is only a
transport format: nothing in it is trusted.

Usage, inside a Lake workspace that can import the modules:

    lake env lean --run ProofLangCertify.lean <out-file> <Module>... -- <decl>...
    lake env lean --run ProofLangCertify.lean <out-file> <File.lean> -- <decl>...

(the second form elaborates the file first, and exports from it).

Format (`PLCERT 1`), one record per line, every record after the ones it
refers to (names, levels and expressions are hash-consed and numbered):

    N <id> <parent> s <json-string>     name component (0 is anonymous)
    N <id> <parent> n <number>
    U <id> z | s <l> | m <a> <b> | i <a> <b> | p <name>
    E <id> v <idx> | s <lvl> | c <name> <n> <lvl>* | a <f> <x>
         | l <bi> <name> <type> <body> | f <bi> <name> <type> <body>
         | z <name> <type> <value> <body> | n <digits> | t <json-string>
         | j <struct> <idx> <expr>
    D AX <name> <type> <nlp> <lp>*
    D DEF <name> <type> <value> <hint> <nlp> <lp>*     (hint: o | a | r<h>)
    D THM <name> <type> <value> <nlp> <lp>*
    D OPQ <name> <type> <value> <nlp> <lp>*
    D QUOT <name> <type> <kind> <nlp> <lp>*            (kind: type|ctor|lift|ind)
    D IND <name> <type> <nparams> <nindices> <nall> <all>* <nctors> <ctor>*
          <isRec> <isReflexive> <nnested> <nlp> <lp>*
    D CTOR <name> <type> <induct> <cidx> <nparams> <nfields> <nlp> <lp>*
    D REC <name> <type> <nall> <all>* <nparams> <nindices> <nmotives>
          <nminors> <k> <nrules> (<ctor> <nfields> <rhs>)* <nlp> <lp>*
    D UNSAFE <name>                                   (never acceptable)
    D THMT <name> <type> <nlp> <lp>*                  `--pins` only: a theorem's
                                                      statement, without proof
    R <name>                                          a requested root

`--pins` (with no declarations) writes every safe non-theorem of the
modules' environment, for `tool/pin_library.dart`, which digests them:
the library pins offline verification checks statements against.

Binder infos are `d i s c` (default, implicit, strict implicit, instance).
An inductive block is written as all its types, then all their
constructors, then its recursors.
-/
import Lean

open Lean

namespace ProofLangCertify

/-- An expression as a hash-consing key, compared with `Expr.equal`, which
takes binder names and binder infos into account. `BEq Expr` ignores
them, so it would merge `∀ {x}, …` with `∀ x, …` and write one where the
other was meant. -/
structure ExprKey where
  e : Expr

instance : BEq ExprKey := ⟨fun a b => a.e.equal b.e⟩
instance : Hashable ExprKey := ⟨fun a => hash a.e⟩

structure State where
  names : Std.HashMap Name Nat := {}
  levels : Std.HashMap Level Nat := {}
  exprs : Std.HashMap ExprKey Nat := {}
  /-- Declarations written so far (by name). -/
  done : Std.HashSet Name := {}
  /-- Declarations being written (cycle guard: an inductive block). -/
  active : Std.HashSet Name := {}
  out : IO.FS.Stream
  /-- `--pins`: write theorems' types only (as axioms, never their
  proofs) and do not follow what proofs mention: library pins digest
  non-theorems only, since a proof cannot change any statement's
  meaning. -/
  pins : Bool := false

abbrev M := StateT State IO

def emit (line : String) : M Unit := do
  (← get).out.putStrLn line

partial def name (n : Name) : M Nat := do
  if n.isAnonymous then return 0
  if let some i := (← get).names.get? n then return i
  let line ← match n with
    | .str p s => do
      let pi ← name p
      pure (fun i => s!"N {i} {pi} s {(toJson s).compress}")
    | .num p k => do
      let pi ← name p
      pure (fun i => s!"N {i} {pi} n {k}")
    | .anonymous => pure (fun _ => "")
  let i := (← get).names.size + 1
  modify fun s => { s with names := s.names.insert n i }
  emit (line i)
  return i

partial def level (l : Level) : M Nat := do
  if let some i := (← get).levels.get? l then return i
  let body ← match l with
    | .zero => pure "z"
    | .succ a => do pure s!"s {← level a}"
    | .max a b => do pure s!"m {← level a} {← level b}"
    | .imax a b => do pure s!"i {← level a} {← level b}"
    | .param n => do pure s!"p {← name n}"
    | .mvar _ => throw (IO.userError "metavariable level in a declaration")
  let i := (← get).levels.size
  modify fun s => { s with levels := s.levels.insert l i }
  emit s!"U {i} {body}"
  return i

def bi : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

partial def expr (e : Expr) : M Nat := do
  if let some i := (← get).exprs.get? ⟨e⟩ then return i
  let body ← match e with
    | .bvar k => pure s!"v {k}"
    | .sort l => do pure s!"s {← level l}"
    | .const n ls => do
      let ni ← name n
      let lis ← ls.mapM level
      pure s!"c {ni} {lis.length}{String.join (lis.map (s!" {·}"))}"
    | .app f a => do pure s!"a {← expr f} {← expr a}"
    | .lam n t b i => do
      pure s!"l {bi i} {← name n} {← expr t} {← expr b}"
    | .forallE n t b i => do
      pure s!"f {bi i} {← name n} {← expr t} {← expr b}"
    | .letE n t v b _ => do
      pure s!"z {← name n} {← expr t} {← expr v} {← expr b}"
    | .lit (.natVal v) => pure s!"n {v}"
    | .lit (.strVal s) => pure s!"t {(toJson s).compress}"
    -- Metadata carries no meaning: it is the same term.
    | .mdata _ x => return ← expr x
    | .proj s k x => do pure s!"j {← name s} {k} {← expr x}"
    | .fvar _ => throw (IO.userError "free variable in a declaration")
    | .mvar _ => throw (IO.userError "metavariable in a declaration")
  let i := (← get).exprs.size
  modify fun s => { s with exprs := s.exprs.insert ⟨e⟩ i }
  emit s!"E {i} {body}"
  return i

def lps (ls : List Name) : M String := do
  let ids ← ls.mapM name
  return s!"{ids.length}{String.join (ids.map (s!" {·}"))}"

def ids (ns : List Name) : M String := do
  let is ← ns.mapM name
  return s!"{is.length}{String.join (is.map (s!" {·}"))}"

/-- The constants [c] refers to (for its own checking). An inductive's
constructors are written with its block, not as dependencies. -/
def deps (c : ConstantInfo) : Array Name :=
  let fromType := c.type.getUsedConstants
  match c with
  | .defnInfo v => fromType ++ v.value.getUsedConstants
  | .thmInfo v => fromType ++ v.value.getUsedConstants
  | .opaqueInfo v => fromType ++ v.value.getUsedConstants
  | .ctorInfo v => fromType.push v.induct
  | .recInfo v =>
    v.rules.foldl (fun acc r => acc ++ r.rhs.getUsedConstants) (fromType ++ v.all.toArray)
  | _ => fromType

mutual

/-- Writes [n] after everything it depends on. -/
partial def decl (env : Environment) (n : Name) : M Unit := do
  if (← get).done.contains n || (← get).active.contains n then return
  let some c := env.find? n
    | throw (IO.userError s!"unknown constant {n}")
  match c with
  | .inductInfo v => block env v.all
  | .ctorInfo v => decl env v.induct
  | .quotInfo _ =>
    -- The four quotient constants come together (Lean's kernel adds them
    -- as one), after `Eq`, which their signatures use.
    decl env ``Eq
    for q in [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] do
      if !(← get).done.contains q then
        if let some qc := env.find? q then
          write qc
          modify fun s => { s with done := s.done.insert q }
  | .thmInfo v =>
    if (← get).pins then
      -- The statement only (`D THMT`, never mistaken for an axiom): no
      -- proof, nothing it cites.
      modify fun s => { s with active := s.active.insert n }
      for d in v.type.getUsedConstants do decl env d
      emit s!"D THMT {← name v.name} {← expr v.type} {← lps v.levelParams}"
      modify fun s => { s with done := s.done.insert n, active := s.active.erase n }
    else
      modify fun s => { s with active := s.active.insert n }
      for d in deps c do decl env d
      write c
      modify fun s => { s with done := s.done.insert n, active := s.active.erase n }
  | _ =>
    modify fun s => { s with active := s.active.insert n }
    for d in deps c do decl env d
    write c
    modify fun s => { s with done := s.done.insert n, active := s.active.erase n }

/-- Writes a (mutual) inductive block: its types, then its constructors,
after their dependencies. Its recursors are ordinary constants
(`decl` writes them on demand, after the block). -/
partial def block (env : Environment) (all : List Name) : M Unit := do
  let infos ← all.mapM fun n => do
    let some (.inductInfo v) := env.find? n
      | throw (IO.userError s!"not an inductive: {n}")
    pure v
  for n in all do modify fun s => { s with active := s.active.insert n }
  let ctors := infos.foldl (fun acc v => acc ++ v.ctors) []
  for c in ctors do modify fun s => { s with active := s.active.insert c }
  for v in infos do
    for d in v.type.getUsedConstants do decl env d
  for cn in ctors do
    if let some c := env.find? cn then
      for d in c.type.getUsedConstants do decl env d
  for v in infos do write (.inductInfo v)
  for cn in ctors do
    if let some c := env.find? cn then write c
  for n in all ++ ctors do
    modify fun s => { s with done := s.done.insert n, active := s.active.erase n }

partial def write (c : ConstantInfo) : M Unit := do
  if c.isUnsafe then
    emit s!"D UNSAFE {← name c.name}"
    return
  let n ← name c.name
  let t ← expr c.type
  let lp ← lps c.levelParams
  match c with
  | .axiomInfo _ => emit s!"D AX {n} {t} {lp}"
  | .defnInfo v =>
    let hint := match v.hints with
      | .opaque => "o"
      | .abbrev => "a"
      | .regular h => s!"r{h}"
    emit s!"D DEF {n} {t} {← expr v.value} {hint} {lp}"
  | .thmInfo v => emit s!"D THM {n} {t} {← expr v.value} {lp}"
  | .opaqueInfo v => emit s!"D OPQ {n} {t} {← expr v.value} {lp}"
  | .quotInfo v =>
    let k := match v.kind with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"
    emit s!"D QUOT {n} {t} {k} {lp}"
  | .inductInfo v =>
    emit (s!"D IND {n} {t} {v.numParams} {v.numIndices} {← ids v.all} " ++
      s!"{← ids v.ctors} {if v.isRec then 1 else 0} " ++
      s!"{if v.isReflexive then 1 else 0} {v.numNested} {lp}")
  | .ctorInfo v =>
    emit s!"D CTOR {n} {t} {← name v.induct} {v.cidx} {v.numParams} {v.numFields} {lp}"
  | .recInfo v =>
    let mut rules := ""
    for r in v.rules do
      rules := rules ++ s!" {← name r.ctor} {r.nfields} {← expr r.rhs}"
    emit (s!"D REC {n} {t} {← ids v.all} {v.numParams} {v.numIndices} " ++
      s!"{v.numMotives} {v.numMinors} {if v.k then 1 else 0} " ++
      s!"{v.rules.length}{rules} {lp}")

end

/-- The constants of [env] that [requested] names. A `?name` is optional (since
0.62.0: a mutual group's members, exported for offline linking): skipped when
the environment lacks it (its module did not compile), not an error. For
`certify` and `main`. -/
def rootsOf (env : Environment) (requested : List String) : List Name :=
  requested.filterMap fun s =>
    if s.startsWith "?" then
      let n := (s.drop 1).toName
      if env.contains n then some n else none
    else some s.toName

/-- Writes to [outFile] the certificate of [roots], with all they depend on in
[env]; with [pins], the statements only. For `certify` and `main`. -/
def writeCertificate (env : Environment) (outFile : System.FilePath)
    (roots : List Name) (pins : Bool) : IO Unit := do
  -- Every root must exist before anything is written: a failure halfway
  -- would leave a truncated certificate in place of the old one.
  for r in roots do
    unless env.contains r do
      throw (IO.userError s!"unknown constant {r}")
  IO.FS.withFile outFile .write fun h => do
    let stream := IO.FS.Stream.ofHandle h
    stream.putStrLn "PLCERT 1"
    let run : M Unit := do
      for r in roots do
        decl env r
        if !pins then emit s!"R {← name r}"
    let _ ← run.run { out := stream, pins := pins }

/-- Writes the certificate of the constants [requested] to [outFile], from
[env]: the environment of the Lean file that calls this, which imports their
modules (since 0.150.1, `lib/src/process/lean_script.dart`). `main`, which loads
them beside the `Lean` this file imports, takes 1.7 GB where that takes
0.3 GB. -/
def certify (env : Environment) (outFile : System.FilePath)
    (requested : List String) : IO Unit :=
  writeCertificate env outFile (rootsOf env requested) false

end ProofLangCertify

open ProofLangCertify in
-- The entry point of the tools that make ProofLang's snapshots and pins, and of
-- a build whose modules cannot be imported beside `Lean` (`certify`).
-- `unsafe` for `enableInitializersExecution` (elaborating a `.lean` file
-- that imports Mathlib); what this writes is still re-checked by ProofLang's
-- kernel.
unsafe def main (args : List String) : IO UInt32 := do
  let pins := args.contains "--pins"
  match args.filter (· != "--pins") with
  | outFile :: rest =>
    let mods := rest.takeWhile (· != "--")
    let requested := (rest.dropWhile (· != "--")).drop 1
    if mods.isEmpty then
      IO.eprintln "usage: lean --run ProofLangCertify.lean [--pins] <out> (<Module>... | <File.lean>) -- <decl>..."
      return 64
    initSearchPath (← findSysroot)
    -- A single `.lean` file instead of modules: elaborate it (its imports
    -- must resolve in the workspace) and export from the result. This is
    -- how the native snapshot gets small helper theorems Lean elaborates,
    -- such as instantiations of Mathlib lemmas at ℝ, without adding a
    -- module to the workspace.
    let env ← match mods with
      | [file] =>
        if file.endsWith ".lean" then do
          -- Mathlib's imports run environment-extension initializers.
          enableInitializersExecution
          let input ← IO.FS.readFile file
          -- Synchronous, so every proof is in the final environment.
          let opts := Elab.async.set {} false
          match ← Elab.runFrontend input opts file `ProofLangNative
              (trustLevel := 1024) with
          | some env => pure env
          | none => throw (IO.userError s!"{file} did not elaborate")
        else
          importModules #[{ module := file.toName }] {} (trustLevel := 1024)
      | _ =>
        importModules (mods.toArray.map ({ module := ·.toName })) {}
          (trustLevel := 1024)
    -- `--pins` with no declarations: every safe non-theorem of the
    -- environment (the library the modules make available), sorted.
    let roots : List Name :=
      if pins && requested.isEmpty then
        (env.constants.map₁.toList.filterMap fun (n, c) =>
          match c with
          | .thmInfo _ => none
          | _ => if c.isUnsafe then none else some n).toArray.qsort
            (·.toString < ·.toString) |>.toList
      else rootsOf env requested
    writeCertificate env outFile roots pins
    return 0
  | [] =>
    IO.eprintln "usage: lean --run ProofLangCertify.lean [--pins] <out> (<Module>... | <File.lean>) -- <decl>..."
    return 64
