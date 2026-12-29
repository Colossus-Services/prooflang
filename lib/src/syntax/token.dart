// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:meta/meta.dart';

import '../source/source_file.dart';

export '../ast/ast_operators.dart' show DurationUnit;

/// Every kind of token the lexer can produce.
///
/// Unicode operators and their ASCII aliases map to the *same* kind
/// (`doc/language_spec.md` §3.4), so nothing after the lexer can tell which
/// spelling was used; [Token.lexeme] keeps the original text for tooling.
enum TokenKind {
  // Literals and names.
  identifier,
  nat,
  decimal,
  string,
  duration,

  /// Verbatim Lean tactic text after `by:` (language spec §3.7).
  rawTactic,

  // Hard keywords.
  kwModule,
  kwImport,
  kwDefinition,
  kwTheorem,
  kwProof,
  kwStructure,
  kwInstance,
  kwLaw,
  kwAxiom,
  kwMatch,
  kwIf,
  kwThen,
  kwElse,
  kwBy,
  kwTrue,
  kwFalse,

  // Logic and binders.
  forall,
  exists,
  existsUnique,
  lambda,

  /// `∏` / `∑` over a finite set (ASCII: the soft keywords `prod` / `sum`).
  bigProd,
  bigSum,
  and,
  or,
  not,
  implies,
  iff,

  // Relations.
  eq,
  neq,
  lt,
  le,
  gt,
  ge,
  mem,
  notMem,
  subset,
  divides,

  /// `a ≡ b (mod n)` (ASCII `===`).
  congruent,

  /// Postfix `n!` (factorial).
  bang,

  /// Prefix `@h`: a variable with no argument filled in (since 0.152.0).
  atSign,

  // Set, arithmetic and function operators.
  union,
  inter,
  setMinus,
  product,
  compose,
  plus,
  minus,
  star,
  slash,
  percent,
  caret,
  mapsTo,
  assign,

  // Punctuation.
  lParen,
  rParen,
  lBracket,
  rBracket,
  lBrace,
  rBrace,

  /// `⦃` and `⦄`: a strict-implicit `∀` binder (since 0.77.0; ASCII `{{`
  /// and `}}`, read as such by the parser in binder position only).
  lStrictBrace,
  rStrictBrace,
  comma,
  colon,
  dot,
  bar,

  // Layout (inserted by the layout pass).
  newline,
  indent,
  dedent,
  eof,
}

/// Canonical (Unicode-first) spelling of each fixed token kind. Used by the
/// AST printer and by "expected X" messages. Kinds without a fixed spelling
/// (identifiers, literals, layout) are absent.
const Map<TokenKind, String> canonicalSpelling = {
  TokenKind.kwModule: 'module',
  TokenKind.kwImport: 'import',
  TokenKind.kwDefinition: 'definition',
  TokenKind.kwTheorem: 'theorem',
  TokenKind.kwProof: 'proof',
  TokenKind.kwStructure: 'structure',
  TokenKind.kwInstance: 'instance',
  TokenKind.kwLaw: 'law',
  TokenKind.kwAxiom: 'axiom',
  TokenKind.kwMatch: 'match',
  TokenKind.kwIf: 'if',
  TokenKind.kwThen: 'then',
  TokenKind.kwElse: 'else',
  TokenKind.kwBy: 'by',
  TokenKind.kwTrue: 'true',
  TokenKind.kwFalse: 'false',
  TokenKind.forall: '∀',
  TokenKind.exists: '∃',
  TokenKind.existsUnique: '∃!',
  TokenKind.lambda: 'λ',
  TokenKind.bigProd: '∏',
  TokenKind.bigSum: '∑',
  TokenKind.and: '∧',
  TokenKind.or: '∨',
  TokenKind.not: '¬',
  TokenKind.implies: '→',
  TokenKind.iff: '↔',
  TokenKind.eq: '=',
  TokenKind.neq: '≠',
  TokenKind.lt: '<',
  TokenKind.le: '≤',
  TokenKind.gt: '>',
  TokenKind.ge: '≥',
  TokenKind.mem: '∈',
  TokenKind.notMem: '∉',
  TokenKind.subset: '⊆',
  TokenKind.divides: '∣',
  TokenKind.congruent: '≡',
  TokenKind.bang: '!',
  TokenKind.atSign: '@',
  TokenKind.union: '∪',
  TokenKind.inter: '∩',
  TokenKind.setMinus: '\\',
  TokenKind.product: '×',
  TokenKind.compose: '∘',
  TokenKind.plus: '+',
  TokenKind.minus: '-',
  TokenKind.star: '*',
  TokenKind.slash: '/',
  TokenKind.percent: '%',
  TokenKind.caret: '^',
  TokenKind.mapsTo: '↦',
  TokenKind.assign: ':=',
  TokenKind.lParen: '(',
  TokenKind.rParen: ')',
  TokenKind.lBracket: '[',
  TokenKind.rBracket: ']',
  TokenKind.lBrace: '{',
  TokenKind.rBrace: '}',
  TokenKind.lStrictBrace: '⦃',
  TokenKind.rStrictBrace: '⦄',
  TokenKind.comma: ',',
  TokenKind.colon: ':',
  TokenKind.dot: '.',
  TokenKind.bar: '|',
};

/// Human-readable description of a token kind for diagnostics.
String describeKind(TokenKind kind) => switch (kind) {
  TokenKind.identifier => 'an identifier',
  TokenKind.nat => 'a natural number',
  TokenKind.decimal => 'a decimal number',
  TokenKind.string => 'a string',
  TokenKind.duration => 'a duration',
  TokenKind.rawTactic => 'a tactic block',
  TokenKind.newline => 'end of line',
  TokenKind.indent => 'an indented block',
  TokenKind.dedent => 'end of block',
  TokenKind.eof => 'end of file',
  _ => "'${canonicalSpelling[kind]}'",
};

/// A lexed token.
@immutable
final class Token {
  final TokenKind kind;
  final SourceSpan span;

  /// Decoded value for literals: [BigInt] for [TokenKind.nat], [String] for
  /// [TokenKind.decimal] (kept textual so no precision is lost),
  /// [TokenKind.string] and [TokenKind.rawTactic], and a
  /// `(BigInt, DurationUnit)` record for [TokenKind.duration].
  final Object? value;

  /// Whether this is the first token on its physical line. The layout pass
  /// uses it to decide where logical lines start.
  final bool firstOnLine;

  const Token(this.kind, this.span, {this.value, this.firstOnLine = false});

  /// The text exactly as written in the source.
  String get lexeme => span.text;

  /// Column (in code units, 0-based) of this token within its line. Only
  /// meaningful for [firstOnLine] tokens, whose preceding text is the line's
  /// indentation (spaces only).
  int get indentColumn =>
      span.start - span.file.lineStartOffset(span.file.lineOf(span.start));

  @override
  String toString() => switch (kind) {
    TokenKind.newline ||
    TokenKind.indent ||
    TokenKind.dedent ||
    TokenKind.eof => kind.name.toUpperCase(),
    TokenKind.rawTactic => 'rawTactic(${_escape(value as String)})',
    _ => '${kind.name}(${_escape(lexeme)})',
  };

  static String _escape(String s) => s.replaceAll('\n', r'\n');
}
