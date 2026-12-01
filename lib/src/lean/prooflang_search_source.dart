// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// The `prooflang_search` support module, embedded so a build never has to
/// locate a package file at run time (which fails in a compiled
/// executable). The editable original is `ProofLangSearch.lean` next to
/// this file; `test/lean/search_source_test.dart` keeps the two identical.
const String proofLangSearchSource = r'''
/-
ProofLang `strategy search(depth, timeout)` (doc/proof_engine.md §3).

A best-first search over a tactic alphabet, with Lean itself as the oracle:
every candidate step is *run* on the real goal state, and the states it
reaches are ranked by how much is left to prove (number of goals, then the
size of their statements). The search stops at the first state with no
goals, logs the script it found, and leaves that state in place — so the
proof is an ordinary Lean proof, checked by the kernel like any other.
Nothing found within the depth and time limits is an error, never a `sorry`.

The generated Lean project includes this file as a module; ProofLang emits
`prooflang_search <depth> <timeout-ms> [lemmas] "<key>"` for each `search`
obligation. The lemmas are the ones the lemma index offers for the goal;
the key is the obligation id, echoed in the found-message so the build
stores the script and replays it next time (`first | (script; done) |
search`).
-/
import Lean
import Aesop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Lean Elab Tactic Meta

namespace ProofLangSearch

/-- A state reached by [script] (tactic texts, in order), with its [score]
(lower is closer to done) and [cost]: the steps that did not close a goal.
Depth limits the cost, not the script length — closing a goal is free —
so a proof that splits into cases (induction) is not penalised for having
to finish each case. -/
structure Node where
  state : Tactic.SavedState
  script : Array String
  score : Nat
  cost : Nat

/-- Tactics tried at every state first: cheap, and failing fast. -/
def cheapSteps : List String :=
  [ "rfl", "assumption", "decide", "omega", "norm_num", "ring", "linarith",
    "positivity", "constructor", "left", "right", "exfalso" ]

/-- Tactics tried at every state last, each on [expensiveHeartbeats] below
the root (since 0.40.0): in a large context each can take its whole budget,
and before
0.40.0 they came before the lemma steps, spending the search's time limit
on the root state alone (the product rule's `strategy search`, after a
dozen hypotheses, found `apply deriv_continuous` only when moved up). -/
def expensiveSteps : List String :=
  [ "simp", "simp_all", "ring_nf", "nlinarith", "aesop" ]

/-- The heartbeat budget (in thousands) of a cheap or lemma step. -/
def stepHeartbeats : Nat := 40000

/-- The heartbeat budget (in thousands) of an expensive step. -/
def expensiveHeartbeats : Nat := 8000

/-- The goals, pretty-printed: the key that detects repeated states. -/
def goalsKey : TacticM String := do
  let parts ← (← getGoals).mapM fun g => do return toString (← ppGoal g)
  return String.intercalate "\n---\n" parts

/-- How much is left to prove: goals first, then their printed size. -/
def score : TacticM Nat := do
  let gs ← getGoals
  let mut s := gs.length * 100000
  for g in gs do
    s := s + (toString (← ppGoal g)).length
  return s

/-- Steps that depend on the main goal: `intro` with an accessible name
(so later steps can refer to it), and `induction` on each local ℕ. -/
def goalSteps : TacticM (Array String) := do
  let some g := (← getGoals).head? | return #[]
  g.withContext do
    let mut steps := #[]
    let t ← whnfR (← instantiateMVars (← g.getType))
    if let .forallE n _ _ _ := t then
      let base := if n.eraseMacroScopes.isAnonymous then `h else n.eraseMacroScopes
      let name := (← getLCtx).getUnusedName base
      steps := steps.push s!"intro {name}"
    for d in ← getLCtx do
      if d.isImplementationDetail || d.userName.hasMacroScopes then continue
      if (← instantiateMVars d.type).isConstOf ``Nat then
        steps := steps.push s!"induction {d.userName}"
    return steps

/-- Steps built from the lemma index, in its order (ProofLang ranks the
lemmas, best first): every `apply` first, which fails fast when the
conclusion does not unify; then the rewrites; the `simp_all` with them all
last, an expensive step (since 0.40.0; before, per lemma `rw`, `simp only`,
`apply`, after a first `simp_all`). -/
def lemmaSteps (lemmas : Array String) : Array String × Array String :=
  Id.run do
    if lemmas.isEmpty then return (#[], #[])
    let mut steps := #[]
    -- `apply L <;> assumption` first: the premises closed by hypotheses
    -- (which assigns what only they fix, `?d` from `hg : HasDerivative g
    -- d₂ a`), one step; a bare `apply` leaves those goals, a state the
    -- ranking puts behind the others.
    for l in lemmas do
      steps := steps.push s!"apply {l} <;> assumption"
    for l in lemmas do
      steps := steps.push s!"apply {l}"
    for l in lemmas do
      steps := steps ++ #[s!"rw [{l}]", s!"simp only [{l}]"]
    return (steps, #[s!"simp_all [{String.intercalate ", " lemmas.toList}]"])

/-- Mathlib's library search, the step that offers every imported lemma
(since 0.50.0): `exact?` looks the goal up in Lean's index of the
imported declarations' conclusions, then closes the premises from the
hypotheses. Tried once per search, on the goal as stated (only `intro`s
before it, no `∀` left), deferred until the search goes past that state
(see [search]); deeper, the lemma steps above cover what ProofLang's own
index offers. -/
def libraryStep : String := "exact?"

/-- The heartbeat budget (in thousands) of [libraryStep]: building the
index of the imports takes most of it, once per file. -/
def libraryHeartbeats : Nat := 200000

/-- The time the search must have left to start [libraryStep] (in ms): a
heartbeat budget does not stop it at the deadline. -/
def libraryMinMs : Nat := 3000

/-- Parses and runs one tactic, with its own heartbeat budget [heartbeats]
(in thousands: so one slow step cannot exhaust the declaration's), on the
current state. -/
def runStep (text : String) (heartbeats : Nat := stepHeartbeats) :
    TacticM Unit := do
  match Parser.runParserCategory (← getEnv) `tactic text with
  | .error e => throwError e
  | .ok stx =>
    let start ← IO.getNumHeartbeats
    withTheReader Core.Context
      (fun c => { c with initHeartbeats := start, maxHeartbeats := heartbeats * 1000 })
      (evalTactic stx)

/-- Whether [proof] depends on `sorryAx`, directly or through the
constants it uses (a project theorem with no proof, or one that failed:
Lean adds those with `sorry`). For [libraryScript]: such a "proof" is no
find, it would fail the obligation's axiom audit on every replay. -/
def usesSorry (proof : Expr) : TacticM Bool := do
  if proof.hasSorry then return true
  for c in proof.getUsedConstants do
    if (← collectAxioms c).contains ``sorryAx then return true
  return false

/-- The step that replays what [libraryStep] found for [goal], now
assigned, or none when the find is no proof (it uses `sorry`; the state is
then [before] again):
- `exact <term>`, the proof term printed on one line, its proofs shown
  (not `⋯`), when that re-elaborates from [before] (the state the library
  search ran in) and closes the goal as the search did;
- else [libraryStep] itself, which searches again on replay.
The state is left after the step. Runtime failures of the replay (its
heartbeats) count as "does not re-elaborate", as in the search loop. -/
def libraryScript (goal : MVarId) (before : Tactic.SavedState) :
    TacticM (Option String) := do
  let after ← saveState
  -- β-reduced: the elaborated term can keep redexes (`(fun {n m} =>
  -- Nat.coprime_comm.mp) h`) that do not elaborate back.
  let proof ← Core.betaReduce (← instantiateMVars (.mvar goal))
  if ← usesSorry proof then
    before.restore (restoreInfo := true)
    return none
  let printed ← tryCatchRuntimeEx
    (goal.withContext do
      let f ← withOptions (fun o => pp.proofs.set o true) (PrettyPrinter.ppExpr proof)
      return some (f.pretty (width := 100000)))
    (fun _ => pure none)
  let replayed ← match printed with
    | some term =>
      if term.contains '\n' then pure none else
      tryCatchRuntimeEx
        (do
          let text := s!"exact {term}"
          before.restore (restoreInfo := true)
          let goalsBefore := (← getGoals).length
          runStep text
          -- The printed term must close the goal as the search did, no more.
          if (← getGoals).length + 1 != goalsBefore then throwError "no replay"
          pure (some text))
        (fun _ => pure none)
    | none => pure none
  match replayed with
  | some text => return some text
  | none =>
    after.restore (restoreInfo := true)
    return some libraryStep

/-- [libraryStep] on [node]'s state (its goal as stated), within the
search's [deadline] (only with [libraryMinMs] left): the script that
closes the goal, or none. The state is [node]'s again when none. For
[search], which runs it once, deferred. -/
def tryLibrary (node : Node) (deadline : Nat) : TacticM (Option (Array String)) := do
  if (← IO.monoMsNow) + libraryMinMs > deadline then return none
  node.state.restore (restoreInfo := true)
  let some g := (← getGoals).head? | return none
  let ok ← tryCatchRuntimeEx (do runStep libraryStep libraryHeartbeats; pure true)
    (fun _ => pure false)
  if !ok then
    node.state.restore (restoreInfo := true)
    return none
  let some step ← libraryScript g node.state | return none
  if !(← getGoals).isEmpty then
    node.state.restore (restoreInfo := true)
    return none
  return some (node.script.push step)

/-- Best-first search from the current state; see the file header. Every
restore also restores the info trees (`restoreInfo := true`): otherwise the
abandoned trial steps' trees stay in the declaration, and linters report
on steps that are not part of the proof (e.g. "unused simp argument"). [key]
names the obligation in the found-message, so ProofLang can store the
script and replay it on the next build instead of searching again. -/
def search (depth timeoutMs : Nat) (lemmas : Array String) (key : String := "") :
    TacticM Unit := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  let root ← saveState
  let mut frontier : Array Node :=
    #[{ state := root, script := #[], score := ← score, cost := 0 }]
  -- Closing steps are free, so the script length needs its own cap.
  let maxScript := depth * 4
  let mut seen : Std.HashSet String := {}
  seen := seen.insert (← goalsKey)
  let mut tried : Nat := 0
  -- The library search, once per search and deferred (since 0.50.0): the
  -- first node whose goal is as stated (only `intro`s before it, no `∀`
  -- left) is kept, and [libraryStep] runs on it when the search is about
  -- to expand a node two steps past it (the nodes one step past it that
  -- score better are expanded first), or has nothing left. A goal the
  -- steps close one level down (`∃ n, n > 3` by `constructor;
  -- constructor`) never pays for it: `exact?` over every lemma concluding
  -- an `∃` can take a 5 s limit.
  let mut libraryNode : Option Node := none
  let mut libraryTried := false
  while !frontier.isEmpty do
    if (← IO.monoMsNow) > deadline then break
    -- Pop the node closest to done.
    let mut best : Option (Nat × Nat) := none -- (index, score)
    for i in [0:frontier.size] do
      if let some n := frontier[i]? then
        match best with
        | some (_, s) => if n.score < s then best := some (i, n.score)
        | none => best := some (i, n.score)
    let some (bi, _) := best | break
    let some node := frontier[bi]? | break
    frontier := frontier.eraseIdxIfInBounds bi
    if node.script.size ≥ maxScript then continue
    -- Two steps past the as-stated node: its library search first.
    let past := (node.script.filter (!·.startsWith "intro ")).size
    if let some ln := libraryNode then
      if !libraryTried && past ≥ 2 then
        libraryTried := true
        tried := tried + 1
        if let some script ← tryLibrary ln deadline then
          let tag := if key.isEmpty then "" else s!" ({key})"
          logInfo m!"ProofLang search found{tag}: {String.intercalate "; " script.toList}"
          return
    node.state.restore (restoreInfo := true)
    let goalsBefore := (← getGoals).length
    -- Cheap, then the goal's own and the lemmas', then the expensive ones
    -- (since 0.40.0): on the full budget at the root, as before 0.40.0 (a
    -- one-step `aesop` proof is still found), on a smaller one deeper.
    let (lemmaCheap, lemmaExpensive) := lemmaSteps lemmas
    let cheap := cheapSteps.toArray ++ (← goalSteps) ++ lemmaCheap
    let expensive := lemmaExpensive ++ expensiveSteps.toArray
    let deep := if node.script.isEmpty then stepHeartbeats else expensiveHeartbeats
    -- The as-stated node, for the deferred library search.
    if libraryNode.isNone && node.script.all (·.startsWith "intro ") then
      let isForall ← match (← getGoals).head? with
        | some g => g.withContext do
            return (← whnfR (← instantiateMVars (← g.getType))).isForall
        | none => pure true
      if !isForall then libraryNode := some node
    let steps := cheap.map (·, stepHeartbeats) ++ expensive.map (·, deep)
    for (step, budget) in steps do
      if (← IO.monoMsNow) > deadline then break
      node.state.restore (restoreInfo := true)
      tried := tried + 1
      let ok ← tryCatchRuntimeEx (do runStep step budget; pure true) (fun _ => pure false)
      if !ok then continue
      let script := node.script.push step
      if (← getGoals).isEmpty then
        let tag := if key.isEmpty then "" else s!" ({key})"
        logInfo m!"ProofLang search found{tag}: {String.intercalate "; " script.toList}"
        return
      let closed := (← getGoals).length < goalsBefore
      let cost := if closed then node.cost else node.cost + 1
      if cost > depth then continue
      let stateKey ← goalsKey
      if seen.contains stateKey then continue
      seen := seen.insert stateKey
      frontier := frontier.push { state := ← saveState, script, score := ← score, cost }
  -- Nothing left to expand: the library search, if it has not run.
  if let some ln := libraryNode then
    if !libraryTried then
      tried := tried + 1
      if let some script ← tryLibrary ln deadline then
        let tag := if key.isEmpty then "" else s!" ({key})"
        logInfo m!"ProofLang search found{tag}: {String.intercalate "; " script.toList}"
        return
  root.restore (restoreInfo := true)
  throwError "ProofLang search: no proof within depth {depth} and {timeoutMs} ms \
    ({tried} steps tried)"

/-- `prooflang_search depth timeoutMs [lemma, …] "key"`. -/
syntax (name := prooflangSearch)
  "prooflang_search " num ppSpace num (" [" ident,* "]")? (ppSpace str)? : tactic

elab_rules : tactic
  | `(tactic| prooflang_search $d:num $t:num $[[$ls,*]]? $[$k:str]?) => do
    let lemmas := match ls with
      | some ls => ls.getElems.map (·.getId.toString)
      | none => #[]
    search d.getNat t.getNat lemmas (k.map (·.getString) |>.getD "")

end ProofLangSearch
''';
