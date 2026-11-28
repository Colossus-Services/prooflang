// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// The parts of ProofLang that need `dart:io`: writing the generated Lake
/// project, running Lean, and the build that ties them together
/// (`doc/lean_backend.md` §3–§5). Everything else is in
/// `package:prooflang/prooflang.dart`, which this library re-exports.
library;

export 'prooflang.dart';
export 'src/cli/cli.dart' show FileSourceProvider, findProject, runCli;
export 'src/lean/lean_build.dart';
export 'src/lean/lean_driver.dart';
export 'src/lean/lean_project.dart';
export 'src/lean/mathlib_locator.dart';
