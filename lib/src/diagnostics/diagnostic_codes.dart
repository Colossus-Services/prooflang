// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:meta/meta.dart';

import 'diagnostic.dart';

/// A stable diagnostic identifier. Codes are part of the public interface
/// (tools and AI agents match on them), so a code is never reused for a
/// different meaning; retired codes stay listed here, commented out.
///
/// Ranges are fixed by `doc/language_spec.md` §8.
@immutable
final class DiagnosticCode {
  final String id;
  final CompilerPhase phase;

  /// A short, generic description used when listing codes.
  final String title;
  final Severity defaultSeverity;

  const DiagnosticCode(
    this.id,
    this.phase,
    this.title, {
    this.defaultSeverity = Severity.error,
  });

  @override
  String toString() => id;
}

/// All codes emitted by the lexer and parser.
abstract final class ParseCodes {
  // --- Lexing: PL1000–PL1099 ---
  static const unexpectedCharacter = DiagnosticCode(
    'PL1001',
    CompilerPhase.parse,
    'unexpected character',
  );
  static const unterminatedString = DiagnosticCode(
    'PL1002',
    CompilerPhase.parse,
    'unterminated string literal',
  );
  static const unterminatedComment = DiagnosticCode(
    'PL1003',
    CompilerPhase.parse,
    'unterminated block comment',
  );
  static const tabIndentation = DiagnosticCode(
    'PL1004',
    CompilerPhase.parse,
    'tab character in indentation',
  );
  static const inconsistentDedent = DiagnosticCode(
    'PL1005',
    CompilerPhase.parse,
    'dedent does not match any enclosing indentation level',
  );
  static const invalidEscape = DiagnosticCode(
    'PL1006',
    CompilerPhase.parse,
    'invalid escape sequence',
  );
  static const emptyTacticBlock = DiagnosticCode(
    'PL1007',
    CompilerPhase.parse,
    'empty `by:` block',
  );

  // --- Parsing: PL1100–PL1999 ---
  static const unexpectedToken = DiagnosticCode(
    'PL1100',
    CompilerPhase.parse,
    'unexpected token',
  );
  static const chainedRelation = DiagnosticCode(
    'PL1101',
    CompilerPhase.parse,
    'chained relations are not supported in edition 1',
  );
  static const expectedDeclaration = DiagnosticCode(
    'PL1102',
    CompilerPhase.parse,
    'expected a declaration',
  );
  static const expectedColon = DiagnosticCode(
    'PL1103',
    CompilerPhase.parse,
    "expected ':'",
  );
  static const expectedExpression = DiagnosticCode(
    'PL1104',
    CompilerPhase.parse,
    'expected an expression',
  );
  static const expectedBlock = DiagnosticCode(
    'PL1105',
    CompilerPhase.parse,
    'expected an indented block',
  );
  static const invalidBinder = DiagnosticCode(
    'PL1106',
    CompilerPhase.parse,
    'invalid binder',
  );
  static const malformedGivenProve = DiagnosticCode(
    'PL1107',
    CompilerPhase.parse,
    'malformed given/prove block',
  );
  static const invalidStructureMember = DiagnosticCode(
    'PL1108',
    CompilerPhase.parse,
    'invalid structure or instance member',
  );
  static const misplacedModuleHeader = DiagnosticCode(
    'PL1109',
    CompilerPhase.parse,
    'misplaced module header',
  );
  static const misplacedImport = DiagnosticCode(
    'PL1110',
    CompilerPhase.parse,
    'import after a declaration',
  );
  static const expectedProofStep = DiagnosticCode(
    'PL1111',
    CompilerPhase.parse,
    'expected a proof step',
  );
  static const expectedIdentifier = DiagnosticCode(
    'PL1112',
    CompilerPhase.parse,
    'expected an identifier',
  );
  static const unclosedBracket = DiagnosticCode(
    'PL1113',
    CompilerPhase.parse,
    'unclosed bracket',
  );
}

/// Codes emitted by the module system and name resolution (PL2xxx).
abstract final class SemanticCodes {
  static const moduleNameMismatch = DiagnosticCode(
    'PL2001',
    CompilerPhase.semantic,
    'module header does not match the file path',
  );
  static const duplicateDeclaration = DiagnosticCode(
    'PL2002',
    CompilerPhase.semantic,
    'duplicate declaration',
  );
  static const ambiguousName = DiagnosticCode(
    'PL2003',
    CompilerPhase.semantic,
    'ambiguous name',
  );
  static const importCycle = DiagnosticCode(
    'PL2004',
    CompilerPhase.semantic,
    'import cycle',
  );
  static const unknownModule = DiagnosticCode(
    'PL2005',
    CompilerPhase.semantic,
    'unknown module',
  );
  static const unknownName = DiagnosticCode(
    'PL2006',
    CompilerPhase.semantic,
    'unknown name',
  );
  static const proofWithoutTheorem = DiagnosticCode(
    'PL2007',
    CompilerPhase.semantic,
    'proof of an unknown theorem',
  );
  static const duplicateProof = DiagnosticCode(
    'PL2008',
    CompilerPhase.semantic,
    'theorem proved twice',
  );
  static const unknownStrategy = DiagnosticCode(
    'PL2009',
    CompilerPhase.semantic,
    'unknown proof strategy',
  );
  static const unknownField = DiagnosticCode(
    'PL2010',
    CompilerPhase.semantic,
    'unknown structure field',
  );
  static const missingField = DiagnosticCode(
    'PL2011',
    CompilerPhase.semantic,
    'missing instance field',
  );
  static const invalidLawReference = DiagnosticCode(
    'PL2012',
    CompilerPhase.semantic,
    'invalid law reference',
  );
  static const notAStructure = DiagnosticCode(
    'PL2013',
    CompilerPhase.semantic,
    'not a structure',
  );
  static const shadowedName = DiagnosticCode(
    'PL2014',
    CompilerPhase.semantic,
    'name shadows an outer binder',
    defaultSeverity: Severity.warning,
  );
  static const invalidPattern = DiagnosticCode(
    'PL2015',
    CompilerPhase.semantic,
    'invalid match pattern',
  );
  static const invalidStrategyArgument = DiagnosticCode(
    'PL2016',
    CompilerPhase.semantic,
    'invalid strategy argument',
  );
  static const unsupportedConstruct = DiagnosticCode(
    'PL2017',
    CompilerPhase.semantic,
    'construct not supported in edition 1',
  );
  static const openObligation = DiagnosticCode(
    'PL2018',
    CompilerPhase.semantic,
    'theorem has no proof',
    defaultSeverity: Severity.info,
  );

  /// Two names in one binding step (since 0.28.0: an `obtain`'s witness and
  /// parts, `obtain n ∈ ℕ, a: P, a: Q`), where the later would hide the
  /// earlier for good.
  static const duplicateStepName = DiagnosticCode(
    'PL2019',
    CompilerPhase.semantic,
    'name repeated in one step',
  );

  /// An extern's `projects field N of Ctor` (since 0.85.0) that cannot be
  /// a projection: `Ctor` is no extern, the extern has no structure
  /// parameter, or the field is not among the constructor's.
  static const invalidProjection = DiagnosticCode(
    'PL2020',
    CompilerPhase.semantic,
    'invalid projection clause',
  );

  /// Universe levels stated wrongly (since 0.142.0): for a constant that
  /// declares none, in another number than it declares, or an extern's own
  /// that leave one of its type's out or name one twice.
  static const invalidLevels = DiagnosticCode(
    'PL2021',
    CompilerPhase.semantic,
    'invalid universe levels',
  );
}

/// Codes emitted by the proof engine (PL4xxx).
abstract final class ProofCodes {
  /// Retired in 0.4.0, when every strategy was implemented; kept so the
  /// code is never reused for another meaning.
  static const strategyFallback = DiagnosticCode(
    'PL4002',
    CompilerPhase.proofGeneration,
    'strategy not yet implemented; using the automatic portfolio',
    defaultSeverity: Severity.info,
  );

  /// `strategy search` found a proof; the message carries the script.
  static const searchFound = DiagnosticCode(
    'PL4003',
    CompilerPhase.proofGeneration,
    'search found a proof',
    defaultSeverity: Severity.info,
  );
}

/// Codes for Lean messages mapped back to ProofLang (PL5xxx).
abstract final class LeanCodes {
  static const leanError = DiagnosticCode(
    'PL5001',
    CompilerPhase.leanCompile,
    'Lean rejected the generated code',
  );
  static const leanWarning = DiagnosticCode(
    'PL5002',
    CompilerPhase.leanCompile,
    'Lean warning',
    defaultSeverity: Severity.warning,
  );
  static const importFailed = DiagnosticCode(
    'PL5003',
    CompilerPhase.leanCompile,
    'an imported module failed to compile',
  );
  static const toolchainUnavailable = DiagnosticCode(
    'PL5900',
    CompilerPhase.leanCompile,
    'the Lean toolchain is not available',
  );
  static const timeout = DiagnosticCode(
    'PL5901',
    CompilerPhase.leanCompile,
    'Lean timed out',
  );
}

/// Codes from the kernel axiom audit (PL6xxx): why a declaration that
/// compiled is nevertheless not verified (`doc/lean_backend.md` §5).
abstract final class KernelCodes {
  static const usesSorry = DiagnosticCode(
    'PL6001',
    CompilerPhase.kernel,
    'proof is incomplete (uses sorry)',
  );
  static const undeclaredAxiom = DiagnosticCode(
    'PL6002',
    CompilerPhase.kernel,
    'proof depends on an undeclared axiom',
  );
  static const missingAudit = DiagnosticCode(
    'PL6003',
    CompilerPhase.kernel,
    'no axiom audit result for a declaration',
  );
}

/// Codes emitted by the Dart-side type checker (PL3xxx). These are early
/// diagnostics; Lean remains the authority (`doc/type_system.md` §1).
abstract final class TypeCodes {
  static const typeMismatch = DiagnosticCode(
    'PL3001',
    CompilerPhase.type,
    'type mismatch',
  );
  static const notAFunction = DiagnosticCode(
    'PL3002',
    CompilerPhase.type,
    'not a function',
  );
  static const tooManyArguments = DiagnosticCode(
    'PL3003',
    CompilerPhase.type,
    'too many arguments',
  );
  static const notAType = DiagnosticCode(
    'PL3004',
    CompilerPhase.type,
    'expected a type',
  );
  static const notASetOrType = DiagnosticCode(
    'PL3005',
    CompilerPhase.type,
    'expected a set or a type after ∈',
  );
  static const noSuchField = DiagnosticCode(
    'PL3006',
    CompilerPhase.type,
    'no such field',
  );
  static const recursionNeedsType = DiagnosticCode(
    'PL3008',
    CompilerPhase.type,
    'recursive definition needs a result type',
  );
  static const expectedProposition = DiagnosticCode(
    'PL3009',
    CompilerPhase.type,
    'expected a proposition',
  );
  static const notASet = DiagnosticCode(
    'PL3010',
    CompilerPhase.type,
    'expected a set',
  );
  static const deferredToLean = DiagnosticCode(
    'PL3900',
    CompilerPhase.type,
    'type left for Lean to infer',
    defaultSeverity: Severity.info,
  );
}
