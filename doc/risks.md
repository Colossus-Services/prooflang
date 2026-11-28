# Technical risks and mitigations

Deliverable 11. Ordered by severity.

| # | Risk | Impact | Mitigation |
|---|---|---|---|
| R1 | **Wrong statement translated.** A Dart bug makes Lean prove a *different* theorem from the one written in ProofLang | Silent loss of meaning. This is the one thing the kernel cannot catch | Statements are emitted readably and shown by `prooflang explain` next to the source. Golden tests pin generated statements. Phase 4 round-trips Lean → PL → Lean and compares hashes. Minimal, definitional rewrites only (`semantic_model.md` §7) |
| R2 | **Dart type checker diverges from Lean** | False errors, or terms elaborated differently | The Dart checker under-approximates and defers to Lean (`type_system.md` §1). The type theory is never re-implemented beyond what inference needs |
| R3 | **"Verified" claimed wrongly** (`sorry`, a hidden axiom, a stale record) | Breaks the core promise | Records are built only by `lean/`. There is an axiom audit via `#print axioms`, an explicit `sorry` check, and records keyed by hash + toolchain. A negative test suite runs (`testing.md`) |
| R4 | **Mathlib churn** (renamed lemmas and notation) | The std table and the portfolio break on upgrade | A single toolchain pin. A CI `#check` of every std table entry. Upgrades are explicit version bumps |
| R5 | **Lean build time and disk** (Mathlib cache ≈ 5 GB; cold build is slow) | A slow feedback loop | `lake exe cache get`, one Lean module per ProofLang module, an incremental cache by dependency hash, `lean`-tagged tests excluded by default locally |
| R6 | **Indentation-sensitive grammar** is hard to recover from errors in | Cascading diagnostics | A separate layout pass, synchronization at DEDENT or a top-level keyword, golden diagnostics tests |
| R7 | **Notation ambiguity** (`∈` as binder or hypothesis, `|`, `:` in quantifiers) | Surprising parses | Each ambiguity has one documented rule (`language_spec.md` §4.1, §5.2) with a test. Ambiguities that cannot be decided are errors, never guesses |
| R8 | **Importer completeness** (Lean is extensible) | An import cannot represent arbitrary Mathlib | Import through elaborated `Expr` via a Lean-side exporter, not a Dart Lean parser. Fall back to level 1 `LeanRaw` |
| R9 | **Scope creep into proof automation** before the core works | No working pipeline | The roadmap gates: no Phase 5 work until the Phase 3 acceptance criteria are met (brief §17) |
| R10 | **Single-package layering decays** | Hard to split later | `test/meta/layering_test.dart` enforces the import rules |
