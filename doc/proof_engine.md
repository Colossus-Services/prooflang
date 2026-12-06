# Proof engine design

Deliverable 8. Status: specification. Phase 3 ships the minimal engine. The
Phase 5 automation is deliberately deferred (brief §17: no speculative
automation before the core compiler works).

## 1. Position in the pipeline

The proof engine consumes **obligations**, produced from IR (`ir_spec.md`
§3.1), and produces **candidates**. A candidate is a Lean tactic script or a
term reference. The engine is independent of both the parser and the code
generator: it imports only `ir/` and `diagnostics/`. **The engine never marks
anything verified.** Only Lean does (`lean_backend.md` §5).

## 2. Strategy interface

```dart
abstract interface class ProofStrategy {
  String get name;                                // 'automatic', 'search', …
  StrategyParams parseArgs(Map<String, IrLiteral> args, DiagnosticSink sink);
  Future<StrategyOutcome> attempt(Obligation goal, ProofContext ctx, StrategyParams params,
                                  ResourceBudget budget);
}

sealed class StrategyOutcome {}
final class Candidate extends StrategyOutcome { ProofNode node; }   // still untrusted
final class GaveUp    extends StrategyOutcome { String reason; }    // the obligation stays open
```

`ProofContext` gives read-only access to:
- the obligation's hypotheses
- the **lemma index**: verified ProofLang theorems plus the std table of Mathlib
  lemmas, keyed by head symbol and semantic hash
- an optional `LeanOracle`, which runs a candidate through Lean and returns
  success, or failure with the remaining goals

Strategies are registered by name in a `StrategyRegistry`. An unknown name is
`PL2009` and lists the registered names. It is a semantic error, raised
during elaboration, as `language_spec.md` §6 says: new strategies never need
grammar changes. Invalid arguments are `PL2016`. Phase 2 validates names and
arguments against the edition-1 table (`automatic`, and `search(depth, timeout)`).

## 3. Strategies by phase

### Phase 3 (first release)

| Strategy | Behaviour |
|---|---|
| `by:` (explicit) | `ByTactic(raw)`. Passed through unchanged |
| `automatic` | a fixed **portfolio**: `first \| rfl \| simp \| omega \| norm_num \| linarith \| positivity \| (simp; ring) \| aesop?`. The exact list is `automaticPortfolio` in `lib/src/proof/proof_planner.dart`, versioned with the Mathlib pin |
| (none) | obligation **open**. The declaration is emitted with `sorry`, reported as `open`, **never** `verified`, and `prooflang verify` exits non-zero |

*As implemented* (`lib/src/proof/proof_planner.dart`):
- The portfolio is
  `rfl, assumption, simp_all, omega, norm_num, linarith, nlinarith,
  positivity, ring, aesop`.
- Each alternative is emitted as `(intros; tac; done)`, so a tactic that only
  makes progress cannot win and leave goals behind.
- Until 0.4.0, `strategy search(…)` ran the same portfolio, with a `PL4002`
  info saying so. It is a real search now (Phase 5, below), and `PL4002` is
  retired.
- The portfolio is part of the toolchain identity of verification records, so
  changing it invalidates them.

`automatic` first runs **direct resolution**:
1. an exact match of the goal's semantic hash against a verified theorem or a
   context hypothesis gives `exact name`
2. a match up to instantiation of leading ∀ gives `exact name _ _`

Only then does it fall back to the portfolio. This is roadmap items 1 and 2
(brief §9) at their simplest.

### Phase 5 (0.4.0)

*As implemented* (`lib/src/proof/proof_planner.dart`, emitted by
`lib/src/lean/lean_codegen.dart`). Every strategy first tries direct
resolution, as `automatic` does.

| Strategy | Generated Lean |
|---|---|
| `induction(on = n)` | `induction n <;> first \| …`. A leading-`∀` variable is introduced by name first (`intro n`). Each case is tried with the user definitions in the goal unfolded (`simp_all [defs]`, then `ring`, `omega` or `nlinarith`), then with the portfolio. That is what lets a recursive definition's equations close the cases |
| `simplify(using = [l…])` | `intros; simp [l…]`, then `all_goals first \| portfolio` for whatever remains |
| `simplify` | the same, with the lemmas the **lemma index** offers for the goal |
| `rewrite(using = [l…])` | `intros; rw [l…]`, then `all_goals first \| portfolio` |
| `search(depth, timeout)` | `set_option maxHeartbeats 0 in prooflang_search depth ms [lemmas] "key"`, or, when a script is stored for the key, `first \| (script; done) \| (search)` |

**The lemma index.** Each theorem whose conclusion, after its leading `∀`s,
is an `=` or `↔` is indexed by the constant heading its left side. A goal is
offered the lemmas whose key occurs in it, in recording order. A theorem is
recorded after it is planned, so it is never its own lemma. An indexed
lemma that is itself unproved shows up as `sorryAx` in the audit of every
theorem using it, so it can never make one verified.

**The shape index** (for `search`). Each theorem is also split into its
hypotheses (its context's, its leading `→` premises and `∀` bounds) and its
conclusion. A goal, split the same way, is offered the theorems whose
conclusion *matches* its own, the lemmas `apply` can use. In a pattern,
every free variable (a parameter, a stripped `∀`) is a wildcard, and the
rest must agree: constants, operators, and variables bound inside the
pattern.
- **Too general.** A conclusion whose sides are only variables (`a = b`,
  `p ≥ n`) would match every goal of its relation. Such a theorem is
  indexed only when it has a specific hypothesis, and it is offered only
  when the goal supplies *all* of its hypotheses: `p ≥ n` from `Prime(p)`
  and `p ∣ n! + 1`.
- **Ranking.** First the theorems whose hypotheses all match one of the
  goal's (so `apply` then `assumption` closes it). Then by how many
  hypotheses match. Then by the more specific conclusion. At most 6 are
  offered.
- **Over-approximation.** Matching ignores repeated wildcards (`f(x, x)`
  matches `f(a, b)`). A candidate is only a step Lean tries, so the worst
  case is a wasted step.

**Script reuse.** `prooflang_search` takes the obligation id (the semantic
hash of its sequent) as a key and echoes it in its found-message.
- **Storage.** The build stores each found script in
  `generated/lean/.prooflang-search.json`, kept per toolchain.
- **Replay.** The next build emits `first | (script; done) | (search)`. A
  found proof costs one run of its steps, and the search remains the
  fallback when the replay fails (a renamed lemma, a Mathlib bump).
- **Lifetime.** Unlike the build cache, entries survive edits to the
  module: the same goal anywhere replays its script.
- **Trust.** Scripts are hints, and Lean checks each replay like any other
  proof. A stale entry costs time, never soundness.

**Search** (`lib/src/lean/ProofLangSearch.lean`) is a best-first search
*inside Lean*. Every candidate step runs on the real goal state, so Lean is
the oracle with no re-elaboration.
- **Steps,** at each state, in this order (since 0.40.0): the cheap
  tactics (`rfl`, `assumption`, `decide`, `omega`, `norm_num`, `ring`,
  `linarith`, `positivity`, `constructor`, `left`, `right`, `exfalso`);
  `intro` with an accessible name and `induction` on each local ℕ; `apply`
  with each offered lemma, in the order offered; `rw` and `simp only` with
  each; then the expensive steps, `simp_all` with them all and `simp`,
  `simp_all`, `ring_nf`, `nlinarith`, `aesop`. Before 0.40.0 the expensive
  tactics came first, and in a large context they could spend the
  wall-clock limit on the first state.
- **The library** (since 0.50.0): once per search, on the goal as stated
  (only `intro`s before it, no `∀` left), Lean's `exact?`, which looks the
  goal up among every lemma the module imports (Mathlib's included) and
  closes the premises from the hypotheses. It runs after the search has
  failed, on its own budget of 200 000 000 heartbeats rather than the
  time limit (its first call in a file indexes the imports, which within
  the limit took the time the other steps needed), so a failing search
  takes longer than its limit. What it
  finds is stored as `exact <term>`, the proof term printed on one line
  (β-reduced, its proofs shown), when that elaborates back, else as
  `exact?`; a find that depends on `sorry` is none. So `φ(p) = p - 1`
  from `Prime(p)` is `exact Nat.totient_prime hp`, which no index of the
  project offered.
- **Offers,** in this order (since 0.40.0): the shape index's (ranked as
  above), then the lemma index's, then the goal's definitions.
- **Ranking.** By remaining goals, then their printed size.
- **Depth.** It counts the steps that do not close a goal, so a proof that
  splits into cases is not penalised for finishing each one. The script
  length is capped at 4 × depth.
- **Budgets.** Each step has its own heartbeat budget (40 000 000), the
  expensive ones a fifth of it below the first state (since 0.40.0: at the
  first state they keep the full one, so a one-step `aesop` proof is found
  as before). There is a wall-clock limit, and repeated goal states are
  skipped.
- **Outcome.** The first closed state wins: Lean logs the script, ProofLang
  reports it as `PL4003` with a `by:` hint, and the verification record
  stores it under `search`. Nothing found is a Lean error, never a `sorry`.
- **Natively** (`build --native`, since 0.50.0), the library step is the
  Mathlib snapshot's theorems, indexed by the shape of their conclusion
  (`native_library.dart`): the relation and the heads of its two sides,
  `≥`/`>` as the `≤`/`<` they unfold to, an `↔` by each direction. One
  whose conclusion is variables only (`Nat.Coprime.symm`) is offered when
  the hypotheses have the heads of all its explicit premises; those come
  first among the 8 tried. Each is `apply`d, then its premises closed by
  `assumption` only, so the native side finds no more than `exact?`
  would (no `NativeReal.lean` fact, no internal name). Each search indexes
  the theorems proved since the last.
- **Packaging.** The tactic ships as the support module
  `ProofLangGenerated.ProofLangSearch`, which is written and compiled only
  when a module uses `search`.

**Structured proofs** (`language_spec.md` §6.1) plan each `have` claim as an
obligation of its own (`StepsPlan`), in the theorem's context extended by
the earlier claims. Every strategy therefore applies per claim.

Still to come: a heuristic that learns step *ordering* from the stored
scripts (today they are only replayed for the same goal).

### Phase 7

- `ai(model = …)`: an external agent receives the JSON obligation (§6) and
  returns tactic text. The candidate goes through Lean like any other.

## 4. Resource limits

`ResourceBudget(timeout, maxDepth, maxLeanCalls, maxHeartbeats)` comes from
the strategy arguments, with project defaults in `prooflang.toml`. The budget
is checked cooperatively between steps, and Lean processes are killed when
the timeout is reached. A timeout is a `GaveUp`, never an error that stops
the build. Edition-1 argument types are durations (`30s`), naturals and
identifiers.

## 5. Caching and reuse

- Candidates are cached by `ObligationId` (the semantic hash of the goal), so an
  obligation proved once is never re-searched.
- A candidate that Lean verified is stored together with its verification record.
  If the toolchain pin changes, all cached candidates are re-verified. Records are
  never trusted across pins.

## 6. Machine-readable obligations (AI interface)

`prooflang inspect --format obligations` emits:

```json
{"id":"pl2:…","origin":{"kind":"theorem","name":"positive_product","span":{…}},
 "context":[{"name":"a","type":"ℝ"},{"name":"h₁","type":"a > 0"}],
 "goal":{"pretty":"a * b > 0","lean":"a * b > 0","ir":{…}},
 "available":[{"name":"mul_pos","statement":"0 < a → 0 < b → 0 < a * b"}],
 "status":"open"}
```

Candidates returned through `prooflang submit` (Phase 7) are untrusted until
Lean verifies them. Their provenance (`ai:<agent>`) is recorded permanently.
