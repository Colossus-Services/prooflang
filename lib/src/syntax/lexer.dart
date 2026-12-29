// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../diagnostics/diagnostic.dart';
import '../diagnostics/diagnostic_codes.dart';
import '../source/source_file.dart';
import 'token.dart';

/// The output of [lex]: the laid-out token stream plus lexing diagnostics.
final class LexResult {
  final SourceFile file;
  final List<Token> tokens;
  final List<Diagnostic> diagnostics;

  LexResult(this.file, List<Token> tokens, List<Diagnostic> diagnostics)
    : tokens = List.unmodifiable(tokens),
      diagnostics = List.unmodifiable(diagnostics);

  bool get hasErrors => diagnostics.any((d) => d.isError);
}

/// Lexes [file] into a token stream that already contains the layout tokens
/// (NEWLINE / INDENT / DEDENT) described in `doc/language_spec.md` §3.2.
///
/// Lexing never throws: problems become diagnostics and the offending text is
/// skipped, so the parser can still report errors further down the file.
LexResult lex(SourceFile file) {
  final sink = DiagnosticSink();
  final raw = _RawLexer(file, sink).scan();
  final laidOut = _Layout(file, sink).apply(raw);
  return LexResult(file, laidOut, sink.toList());
}

/// Whether [name] can be written as a ProofLang identifier: it lexes to a
/// single identifier token (so not a hard keyword like `in` or `fun`, and
/// only identifier characters). Used by the Lean importer to decide which
/// Lean names it must rename.
bool isProofLangIdentifier(String name) {
  if (name.isEmpty) return false;
  final r = lex(SourceFile('<name>', name));
  return r.diagnostics.isEmpty &&
      r.tokens.first.kind == TokenKind.identifier &&
      r.tokens.first.lexeme == name;
}

/// Whether [part] is one part of a Lean name that Lean source writes as it
/// is (since 0.64.0, for an extern's quoted Lean name, `"Bool.true"`): a
/// letter or `_` first, then letters, digits, `_`, `'`, `!`, `?` and
/// subscripts; not a hygiene or numeric part (`_@`, `_hyg`, `12`), which
/// no source spells. Nothing else gets through: a quoted name is copied
/// into the generated Lean, so it must be a name, never a term or more
/// declarations. Used by the parser and the Lean importer.
bool isLeanNamePart(String part) =>
    part != '_@' && part != '_hyg' && _leanNamePart.hasMatch(part);

final _leanNamePart = RegExp(
  r"^[\p{L}_][\p{L}\p{N}_'!?₀-ₜᵢ-ᵪ]*$",
  unicode: true,
);

/// Hard keywords and word-spelled operators (language spec §3.3, §3.4).
const Map<String, TokenKind> _wordTokens = {
  'module': TokenKind.kwModule,
  'import': TokenKind.kwImport,
  'definition': TokenKind.kwDefinition,
  'theorem': TokenKind.kwTheorem,
  'proof': TokenKind.kwProof,
  'structure': TokenKind.kwStructure,
  'instance': TokenKind.kwInstance,
  'law': TokenKind.kwLaw,
  'axiom': TokenKind.kwAxiom,
  'match': TokenKind.kwMatch,
  'if': TokenKind.kwIf,
  'then': TokenKind.kwThen,
  'else': TokenKind.kwElse,
  'by': TokenKind.kwBy,
  'true': TokenKind.kwTrue,
  'false': TokenKind.kwFalse,
  'fun': TokenKind.lambda,
  'forall': TokenKind.forall,
  'exists': TokenKind.exists,
  'and': TokenKind.and,
  'or': TokenKind.or,
  'not': TokenKind.not,
  'implies': TokenKind.implies,
  'iff': TokenKind.iff,
  'in': TokenKind.mem,
  'notin': TokenKind.notMem,
  'subset': TokenKind.subset,
  'union': TokenKind.union,
  'inter': TokenKind.inter,
  'times': TokenKind.product,
  'compose': TokenKind.compose,
  'divides': TokenKind.divides,
};

/// Single-code-point Unicode operators.
const Map<int, TokenKind> _unicodeOperators = {
  0x2200: TokenKind.forall, // ∀
  0x2203: TokenKind.exists, // ∃ (∃! handled separately)
  0x03BB: TokenKind.lambda, // λ
  0x220F: TokenKind.bigProd, // ∏
  0x2211: TokenKind.bigSum, // ∑
  0x2208: TokenKind.mem, // ∈
  0x2209: TokenKind.notMem, // ∉
  0x2286: TokenKind.subset, // ⊆
  0x2227: TokenKind.and, // ∧
  0x2228: TokenKind.or, // ∨
  0x00AC: TokenKind.not, // ¬
  0x2192: TokenKind.implies, // →
  0x2261: TokenKind.congruent, // ≡
  0x2194: TokenKind.iff, // ↔
  0x2260: TokenKind.neq, // ≠
  0x2264: TokenKind.le, // ≤
  0x2265: TokenKind.ge, // ≥
  0x222A: TokenKind.union, // ∪
  0x2229: TokenKind.inter, // ∩
  0x00D7: TokenKind.product, // ×
  0x2218: TokenKind.compose, // ∘
  0x2223: TokenKind.divides, // ∣
  0x21A6: TokenKind.mapsTo, // ↦
  0x2983: TokenKind.lStrictBrace, // ⦃
  0x2984: TokenKind.rStrictBrace, // ⦄
};

/// Kinds that open and close brackets; inside brackets line breaks are not
/// significant.
const _openers = {
  TokenKind.lParen,
  TokenKind.lBracket,
  TokenKind.lBrace,
  TokenKind.lStrictBrace,
};
const _closers = {
  TokenKind.rParen,
  TokenKind.rBracket,
  TokenKind.rBrace,
  TokenKind.rStrictBrace,
};

/// Kinds after which a line break continues the logical line (language spec
/// §3.2, "Continuation").
const _continuationKinds = {
  TokenKind.and,
  TokenKind.or,
  TokenKind.implies,
  TokenKind.iff,
  TokenKind.eq,
  TokenKind.neq,
  TokenKind.lt,
  TokenKind.le,
  TokenKind.gt,
  TokenKind.ge,
  TokenKind.mem,
  TokenKind.notMem,
  TokenKind.subset,
  TokenKind.divides,
  TokenKind.union,
  TokenKind.inter,
  TokenKind.setMinus,
  TokenKind.product,
  TokenKind.compose,
  TokenKind.plus,
  TokenKind.minus,
  TokenKind.star,
  TokenKind.slash,
  TokenKind.percent,
  TokenKind.caret,
  TokenKind.mapsTo,
  TokenKind.assign,
  TokenKind.comma,
};

/// Declaration keywords, used by the layout pass to recover from a bracket
/// left open across declarations.
const _declarationKeywords = {
  TokenKind.kwModule,
  TokenKind.kwImport,
  TokenKind.kwDefinition,
  TokenKind.kwTheorem,
  TokenKind.kwProof,
  TokenKind.kwStructure,
  TokenKind.kwInstance,
  TokenKind.kwLaw,
  TokenKind.kwAxiom,
};

final RegExp _letterRegExp = RegExp(r'^\p{L}$', unicode: true);

bool _isDigit(int c) => c >= 0x30 && c <= 0x39;

bool _isSubscriptDigit(int c) => c >= 0x2080 && c <= 0x2089;

/// Identifier start: a Unicode letter or `_`, except `λ`, which is the lambda
/// operator (as in Lean).
bool _isIdentStart(int c) {
  if ((c >= 0x41 && c <= 0x5A) || (c >= 0x61 && c <= 0x7A) || c == 0x5F) {
    return true;
  }
  if (c < 0x80 || c == 0x03BB) return false;
  return _letterRegExp.hasMatch(String.fromCharCode(c));
}

bool _isIdentPart(int c) =>
    _isIdentStart(c) || _isDigit(c) || _isSubscriptDigit(c);

/// First pass: characters → tokens, without layout tokens.
///
/// Each token records whether it is the first on its physical line; the
/// layout pass turns that into NEWLINE/INDENT/DEDENT.
final class _RawLexer {
  final SourceFile file;
  final DiagnosticSink sink;
  final String text;
  final List<Token> tokens = [];

  int pos = 0;

  /// Whether a token has already been emitted on the current physical line.
  bool tokenOnLine = false;

  /// Column (code units from the line start) of the first token on the
  /// current physical line; the indentation that a `by:` block must exceed.
  int lineIndent = 0;

  _RawLexer(this.file, this.sink) : text = file.text;

  int peekCode([int ahead = 0]) {
    final i = pos + ahead;
    return i < text.length ? text.codeUnitAt(i) : -1;
  }

  /// The code point at [i] (combining a surrogate pair), or -1 at the end.
  int codePointAt(int i) {
    if (i >= text.length) return -1;
    final c = text.codeUnitAt(i);
    if (c >= 0xD800 && c <= 0xDBFF && i + 1 < text.length) {
      final d = text.codeUnitAt(i + 1);
      if (d >= 0xDC00 && d <= 0xDFFF) {
        return 0x10000 + ((c - 0xD800) << 10) + (d - 0xDC00);
      }
    }
    return c;
  }

  static int codeUnitWidth(int codePoint) => codePoint > 0xFFFF ? 2 : 1;

  List<Token> scan() {
    while (true) {
      skipTrivia();
      if (pos >= text.length) break;
      scanToken();
    }
    return tokens;
  }

  void emit(TokenKind kind, int start, int end, {Object? value}) {
    final first = !tokenOnLine;
    if (first) {
      lineIndent = start - file.lineStartOffset(file.lineOf(start));
    }
    tokens.add(
      Token(kind, file.span(start, end), value: value, firstOnLine: first),
    );
    tokenOnLine = true;
  }

  void error(
    DiagnosticCode code,
    int start,
    int end,
    String message, {
    List<String> hints = const [],
  }) {
    sink.report(code, file.span(start, end), message, hints: hints);
  }

  /// Skips spaces, line breaks and comments. Reports tabs used as
  /// indentation (a tab before the first token of a line).
  void skipTrivia() {
    while (pos < text.length) {
      final c = text.codeUnitAt(pos);
      if (c == 0x20) {
        pos++;
      } else if (c == 0x09) {
        if (!tokenOnLine) {
          error(
            ParseCodes.tabIndentation,
            pos,
            pos + 1,
            'tab character in indentation',
            hints: ['indent with spaces; indentation is significant'],
          );
        }
        pos++;
      } else if (c == 0x0A || c == 0x0D) {
        pos++;
        tokenOnLine = false;
      } else if (c == 0x2D && peekCode(1) == 0x2D) {
        // `--` line comment.
        while (pos < text.length &&
            text.codeUnitAt(pos) != 0x0A &&
            text.codeUnitAt(pos) != 0x0D) {
          pos++;
        }
      } else if (c == 0x2F && peekCode(1) == 0x2D) {
        skipBlockComment();
      } else {
        return;
      }
    }
  }

  /// Skips a nestable `/- … -/` comment starting at [pos].
  void skipBlockComment() {
    final start = pos;
    var depth = 0;
    while (pos < text.length) {
      if (text.startsWith('/-', pos)) {
        depth++;
        pos += 2;
      } else if (text.startsWith('-/', pos)) {
        depth--;
        pos += 2;
        if (depth == 0) return;
      } else {
        final c = text.codeUnitAt(pos);
        // A line break inside a comment still ends the physical line.
        if (c == 0x0A || c == 0x0D) tokenOnLine = false;
        pos++;
      }
    }
    error(
      ParseCodes.unterminatedComment,
      start,
      start + 2,
      'unterminated block comment',
      hints: ["close it with '-/'"],
    );
  }

  void scanToken() {
    final start = pos;
    final c = codePointAt(pos);

    if (_isIdentStart(c)) return scanWord(start);
    if (_isDigit(c)) return scanNumber(start);
    if (c == 0x22) return scanString(start);

    // ∃! must be checked before the single-code-point table.
    if (c == 0x2203 && peekCode(1) == 0x21) {
      pos += 2;
      return emit(TokenKind.existsUnique, start, pos);
    }
    final unicodeKind = _unicodeOperators[c];
    if (unicodeKind != null) {
      pos += codeUnitWidth(c);
      return emit(unicodeKind, start, pos);
    }

    // ASCII operators, longest match first.
    for (final (spelling, kind) in _asciiOperators) {
      if (text.startsWith(spelling, pos)) {
        pos += spelling.length;
        return emit(kind, start, pos);
      }
    }

    pos += codeUnitWidth(c);
    error(
      ParseCodes.unexpectedCharacter,
      start,
      pos,
      "unexpected character '${String.fromCharCode(c)}'",
    );
  }

  static const List<(String, TokenKind)> _asciiOperators = [
    ('===', TokenKind.congruent),
    ('<->', TokenKind.iff),
    ('->', TokenKind.implies),
    ('=>', TokenKind.mapsTo),
    (':=', TokenKind.assign),
    ('!=', TokenKind.neq),
    // After `!=` (longest match): `n!` is factorial, `n != m` is ≠.
    ('!', TokenKind.bang),
    ('@', TokenKind.atSign),
    ('<=', TokenKind.le),
    ('>=', TokenKind.ge),
    ('<', TokenKind.lt),
    ('>', TokenKind.gt),
    ('=', TokenKind.eq),
    ('+', TokenKind.plus),
    ('-', TokenKind.minus),
    ('*', TokenKind.star),
    ('/', TokenKind.slash),
    ('%', TokenKind.percent),
    ('^', TokenKind.caret),
    ('\\', TokenKind.setMinus),
    ('(', TokenKind.lParen),
    (')', TokenKind.rParen),
    ('[', TokenKind.lBracket),
    (']', TokenKind.rBracket),
    ('{', TokenKind.lBrace),
    ('}', TokenKind.rBrace),
    (',', TokenKind.comma),
    (':', TokenKind.colon),
    ('.', TokenKind.dot),
    ('|', TokenKind.bar),
  ];

  void scanWord(int start) {
    while (pos < text.length) {
      final cp = codePointAt(pos);
      if (!_isIdentPart(cp)) break;
      pos += codeUnitWidth(cp);
    }
    while (peekCode() == 0x27) {
      pos++; // trailing primes: x'
    }
    final word = text.substring(start, pos);
    if (word == 'exists' && peekCode() == 0x21) {
      pos++;
      return emit(TokenKind.existsUnique, start, pos);
    }
    final kind = _wordTokens[word];
    if (kind == null) return emit(TokenKind.identifier, start, pos);
    emit(kind, start, pos);
    if (kind == TokenKind.kwBy) scanTacticAfterBy();
  }

  void scanNumber(int start) {
    while (_isDigit(peekCode())) {
      pos++;
    }
    // Decimal: a '.' followed by a digit — unless this number is itself a
    // projection index (it directly follows a '.'), so `p.1.2` is `p`, `.`,
    // `1`, `.`, `2` (Lean reads it the same way), not `p . 1.2`.
    final isProjection =
        tokens.isNotEmpty &&
        tokens.last.kind == TokenKind.dot &&
        tokens.last.span.end == start;
    if (!isProjection && peekCode() == 0x2E && _isDigit(peekCode(1))) {
      pos++;
      while (_isDigit(peekCode())) {
        pos++;
      }
      final lexeme = text.substring(start, pos);
      return emit(TokenKind.decimal, start, pos, value: lexeme);
    }
    final digits = BigInt.parse(text.substring(start, pos));
    final unit = durationUnitAt(pos);
    if (unit != null) {
      pos += unit.name.length;
      return emit(TokenKind.duration, start, pos, value: (digits, unit));
    }
    emit(TokenKind.nat, start, pos, value: digits);
  }

  /// A duration suffix at [at], if one is present and not merely the start of
  /// a longer identifier (`3sec` is not a duration).
  DurationUnit? durationUnitAt(int at) {
    for (final unit in const [
      DurationUnit.ms,
      DurationUnit.s,
      DurationUnit.m,
      DurationUnit.h,
    ]) {
      if (text.startsWith(unit.name, at)) {
        final after = codePointAt(at + unit.name.length);
        if (after == -1 || !_isIdentPart(after)) return unit;
      }
    }
    return null;
  }

  void scanString(int start) {
    pos++; // opening quote
    final value = StringBuffer();
    while (true) {
      if (pos >= text.length ||
          text.codeUnitAt(pos) == 0x0A ||
          text.codeUnitAt(pos) == 0x0D) {
        error(
          ParseCodes.unterminatedString,
          start,
          pos,
          'unterminated string literal',
          hints: ['close the string with \'"\' on the same line'],
        );
        return emit(TokenKind.string, start, pos, value: value.toString());
      }
      final c = text.codeUnitAt(pos);
      if (c == 0x22) {
        pos++;
        return emit(TokenKind.string, start, pos, value: value.toString());
      }
      if (c == 0x5C) {
        final e = peekCode(1);
        switch (e) {
          case 0x22:
            value.write('"');
          case 0x5C:
            value.write('\\');
          case 0x6E:
            value.write('\n');
          case 0x74:
            value.write('\t');
          default:
            error(
              ParseCodes.invalidEscape,
              pos,
              pos + 2 > text.length ? text.length : pos + 2,
              'invalid escape sequence',
              hints: [r'valid escapes are \" \\ \n \t'],
            );
        }
        pos += 2;
        continue;
      }
      value.writeCharCode(c);
      pos++;
    }
  }

  /// After the keyword `by`: if a `:` follows, capture the Lean tactic text
  /// verbatim (language spec §3.7) as a single [TokenKind.rawTactic].
  void scanTacticAfterBy() {
    final byIndent = lineIndent;
    var p = pos;
    while (p < text.length && text.codeUnitAt(p) == 0x20) {
      p++;
    }
    if (p >= text.length || text.codeUnitAt(p) != 0x3A) return;
    // `:=` after `by` is not a tactic block.
    if (p + 1 < text.length && text.codeUnitAt(p + 1) == 0x3D) return;
    emit(TokenKind.colon, p, p + 1);
    pos = p + 1;

    final lineEnd = endOfLine(pos);
    final inline = text.substring(pos, lineEnd);
    final inlineTrimmed = inline.trim();
    if (inlineTrimmed.isNotEmpty) {
      final s = pos + inline.indexOf(inlineTrimmed);
      pos = lineEnd;
      emit(
        TokenKind.rawTactic,
        s,
        s + inlineTrimmed.length,
        value: inlineTrimmed,
      );
      return;
    }

    // Block form: following lines indented deeper than the `by` line.
    final lines = <(int start, int end)>[];
    var lastNonBlank = -1;
    var next = nextLineStart(lineEnd);
    while (next != -1) {
      final end = endOfLine(next);
      var i = next;
      while (i < end && text.codeUnitAt(i) == 0x20) {
        i++;
      }
      final blank = text.substring(i, end).trim().isEmpty;
      if (!blank && i - next <= byIndent) break;
      lines.add((next, end));
      if (!blank) lastNonBlank = lines.length - 1;
      next = nextLineStart(end);
    }
    if (lastNonBlank < 0) {
      error(
        ParseCodes.emptyTacticBlock,
        pos - 1,
        pos,
        'empty `by:` block',
        hints: [
          'write Lean tactics on the same line or in an indented block below',
        ],
      );
      emit(TokenKind.rawTactic, pos, pos, value: '');
      return;
    }
    final kept = lines.sublist(0, lastNonBlank + 1);
    var minIndent = -1;
    for (final (s, e) in kept) {
      final line = text.substring(s, e);
      if (line.trim().isEmpty) continue;
      final indent = line.length - line.trimLeft().length;
      if (minIndent < 0 || indent < minIndent) minIndent = indent;
    }
    final body = [
      for (final (s, e) in kept)
        text.substring(s, e).trim().isEmpty
            ? ''
            : text.substring(s + minIndent, e).trimRight(),
    ].join('\n');
    final spanStart = kept.first.$1 + minIndent;
    final spanEnd = kept.last.$2;
    pos = spanEnd;
    // The raw block continues the `by:` line, so it must not be flagged as
    // starting a line (no INDENT is generated for it).
    tokens.add(
      Token(TokenKind.rawTactic, file.span(spanStart, spanEnd), value: body),
    );
  }

  int endOfLine(int from) {
    var i = from;
    while (i < text.length &&
        text.codeUnitAt(i) != 0x0A &&
        text.codeUnitAt(i) != 0x0D) {
      i++;
    }
    return i;
  }

  /// Start of the line after the line break at [lineEnd], or -1 at the end.
  int nextLineStart(int lineEnd) {
    if (lineEnd >= text.length) return -1;
    var i = lineEnd;
    if (text.codeUnitAt(i) == 0x0D &&
        i + 1 < text.length &&
        text.codeUnitAt(i + 1) == 0x0A) {
      i++;
    }
    return i + 1;
  }
}

/// Second pass: inserts NEWLINE / INDENT / DEDENT from line structure.
final class _Layout {
  final SourceFile file;
  final DiagnosticSink sink;

  _Layout(this.file, this.sink);

  List<Token> apply(List<Token> raw) {
    final out = <Token>[];
    final indents = <int>[0];

    /// Open brackets, with the indentation of the line each was opened on;
    /// used to recover when a bracket is never closed.
    final open = <(Token, int)>[];
    var currentLineIndent = 0;

    Token zeroWidth(TokenKind kind, int at) => Token(kind, file.span(at, at));

    bool lastIsLayout() =>
        out.isEmpty ||
        const {
          TokenKind.newline,
          TokenKind.indent,
          TokenKind.dedent,
        }.contains(out.last.kind);

    for (final t in raw) {
      if (t.firstOnLine) {
        final col = t.indentColumn;
        // Recover from an unclosed bracket: a declaration keyword at or left
        // of the line that opened the bracket cannot still be inside it.
        if (open.isNotEmpty &&
            _declarationKeywords.contains(t.kind) &&
            col <= open.first.$2) {
          final (opener, _) = open.first;
          sink.report(
            ParseCodes.unclosedBracket,
            opener.span,
            "unclosed '${opener.lexeme}'",
            hints: ['add the matching closing bracket'],
          );
          open.clear();
        }
        final continuation =
            out.isNotEmpty && _continuationKinds.contains(out.last.kind);
        if (open.isEmpty && !continuation) {
          if (!lastIsLayout()) {
            out.add(zeroWidth(TokenKind.newline, out.last.span.end));
          }
          if (col > indents.last) {
            indents.add(col);
            out.add(zeroWidth(TokenKind.indent, t.span.start));
          } else if (col < indents.last) {
            while (col < indents.last) {
              indents.removeLast();
              out.add(zeroWidth(TokenKind.dedent, t.span.start));
            }
            if (col != indents.last) {
              sink.report(
                ParseCodes.inconsistentDedent,
                file.span(t.span.start, t.span.end),
                'this line is indented to column ${col + 1}, which matches no '
                'enclosing block',
                hints: ['align it with an enclosing block'],
              );
              // Treat the line as a new, deeper level so later lines that
              // return to it stay consistent.
              indents.add(col);
              out.add(zeroWidth(TokenKind.indent, t.span.start));
            }
          }
          currentLineIndent = col;
        }
      }
      out.add(t);
      if (_openers.contains(t.kind)) {
        open.add((t, currentLineIndent));
      } else if (_closers.contains(t.kind) && open.isNotEmpty) {
        open.removeLast();
      }
    }

    if (open.isNotEmpty) {
      final (opener, _) = open.first;
      sink.report(
        ParseCodes.unclosedBracket,
        opener.span,
        "unclosed '${opener.lexeme}'",
        hints: ['add the matching closing bracket'],
      );
    }
    final end = file.text.length;
    if (!lastIsLayout()) {
      out.add(zeroWidth(TokenKind.newline, out.last.span.end));
    }
    while (indents.length > 1) {
      indents.removeLast();
      out.add(zeroWidth(TokenKind.dedent, end));
    }
    out.add(zeroWidth(TokenKind.eof, end));
    return out;
  }
}
