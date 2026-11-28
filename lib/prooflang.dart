// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// ProofLang: a higher-level formal mathematics language compiled to Lean 4.
///
/// This library exposes the whole compiler except what needs `dart:io`:
/// - Phase 1: source model, diagnostics, lexer, parser and AST;
/// - Phase 2: module loading, elaboration into the typed IR, semantic
///   hashing, IR serialization and validation;
/// - Phase 3: proof planning, Lean code generation with source maps, and
///   the verification rules.
///
/// It is web-safe (no `dart:io`): file access goes through [SourceProvider].
/// Running Lean (the Lake project writer, the driver, the build) is in
/// `package:prooflang/prooflang_io.dart`. See `doc/architecture.md`.
library;

export 'src/ast/ast.dart';
export 'src/ast/ast_dump.dart';
export 'src/ast/ast_printer.dart';
export 'src/diagnostics/diagnostic.dart';
export 'src/diagnostics/diagnostic_codes.dart';
export 'src/diagnostics/diagnostic_renderer.dart';
export 'src/ir/ir_canonical.dart';
export 'src/ir/ir_decl.dart';
export 'src/ir/ir_json.dart';
export 'src/ir/ir_ops.dart';
export 'src/ir/ir_printer.dart';
export 'src/ir/ir_term.dart';
export 'src/lean/lean_codegen.dart';
export 'src/lean/lean_messages.dart';
export 'src/lean/lean_names.dart';
export 'src/lean/source_map.dart';
export 'src/lean/toolchain.dart';
export 'src/lean/verification.dart';
export 'src/proof/proof_planner.dart';
export 'src/semantics/compilation.dart';
export 'src/semantics/elaborator.dart';
export 'src/semantics/environment.dart';
export 'src/semantics/project.dart';
export 'src/source/source_file.dart';
export 'src/std/prelude.dart';
export 'src/syntax/lexer.dart';
export 'src/syntax/parser.dart';
export 'src/syntax/token.dart';
export 'src/types/ir_validator.dart';
export 'src/types/unifier.dart';
export 'src/version.dart';
