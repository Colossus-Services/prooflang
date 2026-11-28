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
| `automatic` | a fixed **portfolio**: `first \| rfl \| simp \| omega \| norm_num \| linarith \| positivity \| (simp; ring) \| aesop?`. The exact list is in `lib/src/proof/portfolio.dart`, versioned with the Mathlib pin |
| (none) | obligation **open**. The declaration is emitted with `sorry`, reported as `open`, **never** `verified`, and `prooflang verify` exits non-zero |

*As implemented* (`lib/src/proof/proof_planner.dart`):
- The portfolio is
  `rfl, assumption, simp_all, omega, norm_num, linarith, nlinarith,
  positivity, ring, aesop`.
- Each alternative is emitted as `(intros; tac; done)`, so a tactic that only
  makes progress cannot win and leave goals behind.
- `strategy search(…)` is accepted and validated. Until Phase 5 it runs the
  same portfolio, with a `PL4002` info saying so. Benchmark 20
  (`identity_is_unique`) closes this way.
- The portfolio is part of the toolchain identity of verification records, so
  changing it invalidates them.

`automatic` first runs **direct resolution**:
1. an exact match of the goal's semantic hash against a verified theorem or a
   context hypothesis gives `exact name`
2. a match up to instantiation of leading ∀ gives `exact name _ _`

Only then does it fall back to the portfolio. This is roadmap items 1 and 2
(brief §9) at their simplest.

### Phase 5 (later)

- `rewrite` / `simplify` with user-provided lemma sets
- `induction(on = n)`: structural induction skeleton, with each case
  re-submitted to `automatic`
- `search(depth, timeout)`: best-first search over a tactic alphabet,
  using the `LeanOracle` to evaluate partial proofs. Each node is a Lean
  goal state. The heuristic is the number of goals and their size
- lemma discovery: index queries by head symbol, conclusion shape and
  hypothesis shapes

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
{"id":"pl1:…","origin":{"kind":"theorem","name":"positive_product","span":{…}},
 "context":[{"name":"a","type":"ℝ"},{"name":"h₁","type":"a > 0"}],
 "goal":{"pretty":"a * b > 0","lean":"a * b > 0","ir":{…}},
 "available":[{"name":"mul_pos","statement":"0 < a → 0 < b → 0 < a * b"}],
 "status":"open"}
```

Candidates returned through `prooflang submit` (Phase 7) are untrusted until
Lean verifies them. Their provenance (`ai:<agent>`) is recorded permanently.
