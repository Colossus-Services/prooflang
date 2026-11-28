// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../proof/proof_planner.dart';

/// The Lean toolchain ProofLang generates code for and verifies against
/// (`doc/lean_backend.md` §1). This is the **single** place the pins live:
/// the generated `lean-toolchain` and `lakefile.toml` are written from it,
/// and verification records carry [identity], so changing a pin invalidates
/// every record.
abstract final class LeanToolchain {
  static const lean = 'leanprover/lean4:v4.36.0';
  static const mathlibRev = 'v4.36.0';
  static const mathlibGit = 'https://github.com/leanprover-community/mathlib4';

  /// Name of the generated Lean library and the prefix of its modules.
  static const libraryName = 'ProofLangGenerated';

  /// Axioms a verified declaration may depend on: Lean's standard ones
  /// (`doc/lean_backend.md` §5). Anything else must be a ProofLang `axiom`.
  static const allowedAxioms = {'propext', 'Classical.choice', 'Quot.sound'};

  /// What a verification record is valid for: the toolchain pins plus the
  /// proof portfolio (changing the portfolio changes what `automatic`
  /// produces, hence what was checked).
  static String get identity =>
      '$lean+mathlib@$mathlibRev+portfolio:${automaticPortfolio.join(',')}';
}
