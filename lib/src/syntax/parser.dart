// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import '../ast/ast.dart';
import '../diagnostics/diagnostic.dart';
import '../diagnostics/diagnostic_codes.dart';
import '../source/source_file.dart';
import 'lexer.dart';
import 'precedence.dart';
import 'token.dart';

/// The output of [parse]: the module AST plus every lexing and parsing
/// diagnostic, ordered by source position.
final class ParseResult {
  final SourceFile file;
  final AstModule module;
  final List<Diagnostic> diagnostics;

  ParseResult(this.file, this.module, List<Diagnostic> diagnostics)
    : diagnostics = List.unmodifiable(diagnostics);

  bool get hasErrors => diagnostics.any((d) => d.isError);
}

/// Parses a whole `.prooflang` file. Never throws on malformed input: the
/// parser recovers at declaration and block-line boundaries, so one run
/// reports many errors.
ParseResult parse(SourceFile file) {
  final lexed = lex(file);
  final parser = Parser(file, lexed.tokens);
  final module = parser.parseModule();
  return ParseResult(
    file,
    module,
    _sortedByPosition([
      ...lexed.diagnostics,
      ..._withoutLexCascades(parser.diagnostics, lexed.diagnostics),
    ]),
  );
}

/// Drops parser diagnostics that start exactly where a lexer error does. The
/// lexer's message names the root cause (say, a bad dedent), and the parser
/// error at the same token is only its consequence.
List<Diagnostic> _withoutLexCascades(
  List<Diagnostic> parserDiagnostics,
  List<Diagnostic> lexDiagnostics,
) {
  final lexErrorStarts = {
    for (final d in lexDiagnostics)
      if (d.isError) d.span.start,
  };
  return [
    for (final d in parserDiagnostics)
      if (!lexErrorStarts.contains(d.span.start)) d,
  ];
}

/// Convenience for tools and tests: parses [text] held in memory.
ParseResult parseString(String text, {String uri = '<memory>'}) =>
    parse(SourceFile(uri, text));

/// Parses a single expression (the whole text must be one expression). Used
/// by tests and by tools that evaluate a proposition typed by a user.
({Expr? expr, List<Diagnostic> diagnostics}) parseExpressionString(
  String text, {
  String uri = '<memory>',
}) {
  final file = SourceFile(uri, text);
  final lexed = lex(file);
  final parser = Parser(file, lexed.tokens);
  final expr = parser.parseStandaloneExpression();
  return (
    expr: expr,
    diagnostics: _sortedByPosition([
      ...lexed.diagnostics,
      ...parser.diagnostics,
    ]),
  );
}

List<Diagnostic> _sortedByPosition(List<Diagnostic> list) {
  // A stable sort keeps the report order for diagnostics at the same offset.
  final indexed = [for (var i = 0; i < list.length; i++) (i, list[i])];
  indexed.sort((a, b) {
    final c = a.$2.span.start.compareTo(b.$2.span.start);
    return c != 0 ? c : a.$1.compareTo(b.$1);
  });
  return [for (final (_, d) in indexed) d];
}

/// Thrown after a diagnostic has been recorded, to unwind to the nearest
/// recovery point. It carries nothing: the diagnostic is already reported.
final class _ParseError implements Exception {
  const _ParseError();
}

/// A saved parser position, for the few constructs that need backtracking
/// (`given:` lines and `{…}`), restoring diagnostics too.
typedef _Mark = ({
  int index,
  int depth,
  int lastEnd,
  TokenKind? lastKind,
  int diagnosticCount,
});

const _declarationStarts = {
  TokenKind.kwDefinition,
  TokenKind.kwTheorem,
  TokenKind.kwProof,
  TokenKind.kwStructure,
  TokenKind.kwInstance,
  TokenKind.kwLaw,
  TokenKind.kwAxiom,
  TokenKind.kwImport,
  TokenKind.kwModule,
};

/// Recursive-descent parser for declarations with a Pratt parser for
/// expressions (`doc/language_spec.md` §4–§5).
final class Parser {
  final SourceFile file;
  final List<Token> tokens;
  final List<Diagnostic> diagnostics = [];

  int _index = 0;

  /// Current block nesting: +1 per INDENT consumed, -1 per DEDENT. Recovery
  /// uses it to find the end of the construct that failed.
  int _depth = 0;

  /// End offset of the last consumed *non-layout* token, so node spans never
  /// include the zero-width layout tokens.
  int _lastEnd = 0;

  /// Kind of the last consumed token (layout included). A line whose
  /// expression ended in a nested block has already consumed its DEDENT, so
  /// it needs no NEWLINE (see [_expectLineEnd]).
  TokenKind? _lastKind;

  Parser(this.file, this.tokens);

  // ---------------------------------------------------------------------
  // Token helpers
  // ---------------------------------------------------------------------

  Token get _current => tokens[_index];

  Token _peek([int ahead = 1]) {
    final i = _index + ahead;
    return i < tokens.length ? tokens[i] : tokens.last;
  }

  bool _at(TokenKind kind) => _current.kind == kind;

  /// Whether the current token is the identifier [word] (soft keywords).
  bool _atWord(String word, [int ahead = 0]) {
    final t = ahead == 0 ? _current : _peek(ahead);
    return t.kind == TokenKind.identifier && t.lexeme == word;
  }

  Token _advance() {
    final t = _current;
    if (t.kind != TokenKind.eof) _index++;
    switch (t.kind) {
      case TokenKind.indent:
        _depth++;
      case TokenKind.dedent:
        _depth--;
      case TokenKind.newline || TokenKind.eof:
        break;
      default:
        _lastEnd = t.span.end;
    }
    _lastKind = t.kind;
    return t;
  }

  bool _accept(TokenKind kind) {
    if (!_at(kind)) return false;
    _advance();
    return true;
  }

  SourceSpan _spanFrom(int start) =>
      file.span(start, _lastEnd < start ? start : _lastEnd);

  _Mark _mark() => (
    index: _index,
    depth: _depth,
    lastEnd: _lastEnd,
    lastKind: _lastKind,
    diagnosticCount: diagnostics.length,
  );

  void _reset(_Mark m) {
    _index = m.index;
    _depth = m.depth;
    _lastEnd = m.lastEnd;
    _lastKind = m.lastKind;
    diagnostics.removeRange(m.diagnosticCount, diagnostics.length);
  }

  /// Describes the current token for "found …" messages.
  String _found() {
    final t = _current;
    return switch (t.kind) {
      TokenKind.identifier ||
      TokenKind.nat ||
      TokenKind.decimal ||
      TokenKind.duration => "'${t.lexeme}'",
      TokenKind.string => 'a string',
      _ when canonicalSpelling.containsKey(t.kind) => "'${t.lexeme}'",
      _ => describeKind(t.kind),
    };
  }

  /// Records a diagnostic at the current token and unwinds.
  Never _fail(
    DiagnosticCode code,
    String message, {
    List<String> hints = const [],
  }) {
    _error(code, _current.span, message, hints: hints);
    throw const _ParseError();
  }

  void _error(
    DiagnosticCode code,
    SourceSpan span,
    String message, {
    List<String> hints = const [],
  }) {
    diagnostics.add(Diagnostic(code, span, message, hints: hints));
  }

  Token _expect(
    TokenKind kind,
    String context, {
    DiagnosticCode code = ParseCodes.unexpectedToken,
    List<String> hints = const [],
  }) {
    if (_at(kind)) return _advance();
    _fail(
      code,
      'expected ${describeKind(kind)} $context, found ${_found()}',
      hints: hints,
    );
  }

  Token _expectColon(String context, {List<String> hints = const []}) =>
      _expect(
        TokenKind.colon,
        context,
        code: ParseCodes.expectedColon,
        hints: hints,
      );

  Identifier _expectIdentifier(String context) {
    if (_at(TokenKind.identifier)) {
      final t = _advance();
      return Identifier(t.span, t.lexeme);
    }
    final isKeyword =
        canonicalSpelling.containsKey(_current.kind) &&
        RegExp(r'^[a-z]').hasMatch(_current.lexeme);
    _fail(
      ParseCodes.expectedIdentifier,
      'expected an identifier $context, found ${isKeyword ? 'the keyword ' : ''}${_found()}',
      hints: [
        if (isKeyword) "'${_current.lexeme}' is reserved; choose another name",
      ],
    );
  }

  /// Ends a logical line. A line whose last construct was an indented block
  /// already consumed that block's DEDENT, which ends the line too.
  void _expectLineEnd(String context) {
    if (_lastKind == TokenKind.dedent) return;
    if (_accept(TokenKind.newline)) return;
    _fail(
      ParseCodes.unexpectedToken,
      'expected end of line $context, found ${_found()}',
    );
  }

  void _expectIndent(String context) {
    if (_accept(TokenKind.indent)) return;
    _fail(
      ParseCodes.expectedBlock,
      'expected an indented block $context',
      hints: ['indent the following lines more than this one'],
    );
  }

  void _expectDedent(String context) {
    if (_accept(TokenKind.dedent)) return;
    _fail(
      ParseCodes.unexpectedToken,
      'expected end of block $context, found ${_found()}',
    );
  }

  // ---------------------------------------------------------------------
  // Recovery
  // ---------------------------------------------------------------------

  /// Skips to the next top-level declaration (or EOF).
  void _synchronizeTopLevel() {
    while (!_at(TokenKind.eof)) {
      if (_depth <= 0 &&
          (_declarationStarts.contains(_current.kind) ||
              _atExternStart() ||
              _atClassStart() ||
              _atInductiveStart() ||
              _atMutualDeclarationStart() ||
              _atCoercionStart()) &&
          _current.firstOnLine) {
        _depth = 0;
        return;
      }
      _advance();
    }
    _depth = 0;
  }

  /// Skips the rest of the current line of a block at [depth] (including any
  /// nested block), so the next item of the block can be parsed. Stops early
  /// if the block itself ends.
  void _synchronizeLine(int depth) {
    while (!_at(TokenKind.eof)) {
      if (_depth < depth) return;
      if (_depth == depth && _at(TokenKind.dedent)) return;
      if (_depth == depth && _at(TokenKind.newline)) {
        _advance();
        return;
      }
      final t = _advance();
      // A nested block that closed back at our depth also ends the line.
      if (t.kind == TokenKind.dedent && _depth == depth) return;
    }
  }

  /// Parses the items of an indented block (after its INDENT), recovering
  /// line by line, until the block's DEDENT (consumed).
  void _parseBlockItems(String context, void Function() parseItem) {
    final depth = _depth;
    while (!_at(TokenKind.dedent) && !_at(TokenKind.eof)) {
      if (_accept(TokenKind.newline)) continue;
      try {
        parseItem();
      } on _ParseError {
        _synchronizeLine(depth);
      }
      if (_depth < depth) return; // recovery consumed the block end
    }
    if (_at(TokenKind.dedent)) {
      _advance();
    } else {
      _expectDedent(context);
    }
  }

  // ---------------------------------------------------------------------
  // Module
  // ---------------------------------------------------------------------

  AstModule parseModule() {
    ModuleHeader? header;
    final imports = <ImportDecl>[];
    final declarations = <Declaration>[];
    var seenAny = false;

    while (!_at(TokenKind.eof)) {
      if (_accept(TokenKind.newline)) continue;
      final t = _current;
      try {
        switch (t.kind) {
          case TokenKind.indent:
            _error(
              ParseCodes.unexpectedToken,
              _peek().span,
              'unexpected indentation at the top level',
              hints: ['top-level declarations start at column 1'],
            );
            _advance();
            _synchronizeTopLevel();
          case TokenKind.kwModule:
            final h = _parseModuleHeader();
            if (seenAny || header != null) {
              _error(
                ParseCodes.misplacedModuleHeader,
                h.span,
                'the module header must be the first line of the file',
              );
            } else {
              header = h;
            }
            seenAny = true;
          case TokenKind.kwImport:
            final i = _parseImport();
            if (declarations.isNotEmpty) {
              _error(
                ParseCodes.misplacedImport,
                i.span,
                'imports must come before all declarations',
                hints: ['move this import to the top of the file'],
              );
            }
            imports.add(i);
            seenAny = true;
          case _ when _declarationStarts.contains(t.kind):
            declarations.add(_parseDeclaration());
            seenAny = true;
          case _ when _atExternStart():
            declarations.add(_parseExtern());
            seenAny = true;
          case _ when _atClassStart():
            final start = _advance().span.start; // 'class'
            final name = _expectIdentifier('after class');
            declarations.add(_parseStructure(start, name, isClass: true));
            seenAny = true;
          case _ when _atInductiveStart():
            declarations.add(_parseInductive());
            seenAny = true;
          case _ when _atMutualDeclarationStart():
            final mutualStart = _advance().span.start; // 'mutual'
            declarations.add(
              _parseDeclaration(mutual: true, mutualStart: mutualStart),
            );
            seenAny = true;
          case _ when _atCoercionStart():
            declarations.add(_parseCoercion());
            seenAny = true;
          default:
            _fail(
              ParseCodes.expectedDeclaration,
              'expected a declaration, found ${_found()}',
              hints: [
                'declarations start with definition, theorem, proof, '
                    'structure, instance, law, axiom or extern',
              ],
            );
        }
      } on _ParseError {
        _synchronizeTopLevel();
      }
    }
    return AstModule(
      file.span(0, file.text.length),
      header: header,
      imports: imports,
      declarations: declarations,
    );
  }

  /// Parses one expression filling the whole input (see
  /// [parseExpressionString]).
  Expr? parseStandaloneExpression() {
    try {
      final e = _parseExpr();
      _expectLineEnd('after the expression');
      if (!_at(TokenKind.eof)) {
        _fail(
          ParseCodes.unexpectedToken,
          'expected end of input, found ${_found()}',
        );
      }
      return e;
    } on _ParseError {
      return null;
    }
  }

  QualifiedName _parseQualifiedName(String context) {
    final start = _current.span.start;
    final parts = [_expectIdentifier(context)];
    while (_accept(TokenKind.dot)) {
      parts.add(_expectIdentifier(context));
    }
    return QualifiedName(_spanFrom(start), parts);
  }

  /// An extern's Lean name: dotted ProofLang identifiers (`Nat.Prime`), or
  /// since 0.64.0 a string (`"Bool.true"`) for one a part of which is no
  /// ProofLang identifier (a keyword, `true`, `not`). The parts are the
  /// same either way, each a Lean name part ([isLeanNamePart]: the name is
  /// copied into the generated Lean, so it must be a name); the printer
  /// keeps the form that was written (the importer quotes exactly when it
  /// is needed). For [_parseExtern].
  QualifiedName _parseLeanName() {
    if (_current.kind != TokenKind.string) {
      return _parseQualifiedName('as the Lean name');
    }
    final t = _advance();
    final text = t.value as String;
    final parts = text.split('.');
    if (text.isEmpty || !parts.every(isLeanNamePart)) {
      _error(
        ParseCodes.expectedIdentifier,
        t.span,
        "'$text' is not a Lean name",
        hints: ['write the dotted name, e.g. "Bool.true"'],
      );
    }
    return QualifiedName(t.span, [
      for (final p in parts) Identifier(t.span, p),
    ], quoted: true);
  }

  ModuleHeader _parseModuleHeader() {
    final start = _advance().span.start;
    final name = _parseQualifiedName('after module');
    _expectLineEnd('after the module name');
    return ModuleHeader(_spanFrom(start), name);
  }

  /// `import A.B`, or `import lean A.B`. `lean` is a soft keyword here: it
  /// marks a Lean import only when another name follows on the line, so
  /// `import lean` and `import lean.X` still import ProofLang modules.
  ImportDecl _parseImport() {
    final start = _advance().span.start;
    final isLean = _atWord('lean') && _peek().kind == TokenKind.identifier;
    if (isLean) _advance();
    final name = _parseQualifiedName('after import');
    _expectLineEnd('after the imported module name');
    return ImportDecl(_spanFrom(start), name, isLean: isLean);
  }

  // ---------------------------------------------------------------------
  // Declarations
  // ---------------------------------------------------------------------

  /// `extern` is a *soft* keyword (`doc/language_spec.md` §10: new hard
  /// keywords need a new edition): it starts a declaration only at the start
  /// of a line and when a name follows, so `extern` stays a usable
  /// identifier everywhere else.
  bool _atExternStart() =>
      _atWord('extern') &&
      _current.firstOnLine &&
      _peek().kind == TokenKind.identifier;

  /// `class Name(params): …` — a structure whose instances Lean finds by
  /// typeclass search. A soft keyword, like `extern`: only at the start of
  /// a top-level line and followed by a name.
  bool _atClassStart() =>
      _atWord('class') &&
      _current.firstOnLine &&
      _peek().kind == TokenKind.identifier;

  /// `coercion f` — a soft keyword, like `extern`.
  bool _atCoercionStart() =>
      _atWord('coercion') &&
      _current.firstOnLine &&
      _peek().kind == TokenKind.identifier;

  /// `coercion f` (or `coercion Module.f`) through the end of its line.
  CoercionDecl _parseCoercion() {
    final start = _advance().span.start; // 'coercion'
    final fn = _parsePostfix(_parseAtom());
    _expectLineEnd('after the coercion');
    final name = Identifier(
      fn.span,
      'coe_${fn.span.text.replaceAll('.', '_')}',
    );
    return CoercionDecl(_spanFrom(start), name, fn);
  }

  /// `inductive Name(params):` (or `mutual inductive …`) — soft keywords,
  /// like `class`.
  bool _atInductiveStart() =>
      _current.firstOnLine &&
      ((_atWord('inductive') && _peek().kind == TokenKind.identifier) ||
          (_atWord('mutual') &&
              _peek().kind == TokenKind.identifier &&
              _peek().lexeme == 'inductive' &&
              _peek(2).kind == TokenKind.identifier));

  /// `[mutual] inductive Name(params) [→ T]:` then one constructor per
  /// indented line, `name`, `name(fields)`, optionally `→ result`.
  InductiveDecl _parseInductive() {
    final start = _current.span.start;
    final mutual = _atWord('mutual');
    if (mutual) _advance();
    _advance(); // 'inductive'
    final name = _expectIdentifier('after inductive');
    final params = _parseOptionalParams();
    // A full type: the header's `:` ends it (`→ ℕ → Type:`).
    final type = _accept(TokenKind.implies) ? _parseExpr() : null;
    _expectColon('after the inductive header');
    _expectLineEnd('after the inductive header');
    _expectIndent('with the constructors');
    final constructors = <ConstructorDecl>[];
    _parseBlockItems('of the inductive type', () {
      final ctorStart = _current.span.start;
      final ctorName = _expectIdentifier('as a constructor name');
      final fields = _parseOptionalParams();
      final result = _accept(TokenKind.implies) ? _parseExpr() : null;
      _expectLineEnd('after the constructor');
      constructors.add(
        ConstructorDecl(
          _spanFrom(ctorStart),
          ctorName,
          params: fields,
          result: result,
        ),
      );
    });
    return InductiveDecl(
      _spanFrom(start),
      name,
      params: params,
      constructors: constructors,
      type: type,
      mutual: mutual,
    );
  }

  /// `extern Name(params) → Type = Lean.Name [from Lean.Module] [unfolds to
  /// body]`.
  ///
  /// The type is parsed above the relations, so the `=` that introduces the
  /// Lean name ends it (otherwise `Prop = Nat.Prime` would be an equation);
  /// a function-typed result therefore needs parentheses. `unfolds to`
  /// (since 0.65.0) is a pair of soft keywords, as `from` is: `unfolds` is
  /// no module name part only when `to` follows it.
  ExternDecl _parseExtern() {
    final start = _advance().span.start; // 'extern'
    // `extern class Name(…)`: `class` followed by a name.
    final isClass = _atWord('class') && _peek().kind == TokenKind.identifier;
    if (isClass) _advance();
    final name = _expectIdentifier('after extern');
    // `extern Small.{w, v}(…)` (since 0.142.0): its universe parameters.
    List<Identifier>? levelParams;
    if (_at(TokenKind.dot) && _peek().kind == TokenKind.lBrace) {
      _advance();
      _advance();
      levelParams = [_expectIdentifier("after '.{'")];
      while (_accept(TokenKind.comma)) {
        levelParams.add(_expectIdentifier('as a universe parameter'));
      }
      _expect(TokenKind.rBrace, 'after the universe parameters');
    }
    final params = _parseOptionalParams();
    _expect(
      TokenKind.implies,
      'before the type of the extern',
      hints: ['write `extern ${name.name}(…) → Type = Lean.name`'],
    );
    final type = _parseExpr(membershipDomainPower);
    _expect(
      TokenKind.eq,
      'before the Lean name',
      hints: [
        'write `extern ${name.name}(…) → Type = Lean.name`',
        'a function-typed result needs parentheses: `→ (ℕ → ℕ)`',
      ],
    );
    final leanName = _parseLeanName();
    QualifiedName? leanModule;
    if (_atWord('from')) {
      _advance();
      leanModule = _parseQualifiedName('as the Lean module');
    }
    // `projects field N of Ctor` (since 0.85.0), soft keywords as `from`:
    // `projects` starts the clause only when `field` follows it.
    int? projectedField;
    Identifier? projectedConstructor;
    if (_atWord('projects') && _atWord('field', 1)) {
      _advance(); // 'projects'
      _advance(); // 'field'
      final field = _expect(
        TokenKind.nat,
        'as the projected field',
        hints: ['write `projects field 1 of Ctor` (fields count from 1)'],
      );
      projectedField = (field.value as BigInt).toInt();
      if (!_atWord('of')) {
        _fail(
          ParseCodes.unexpectedToken,
          "expected 'of' after the projected field",
          hints: ['write `projects field $projectedField of Ctor`'],
        );
      }
      _advance(); // 'of'
      projectedConstructor = _expectIdentifier('as the projected constructor');
    }
    Expr? unfolding;
    if (_atWord('unfolds') && _atWord('to', 1)) {
      _advance(); // 'unfolds'
      _advance(); // 'to'
      unfolding = _parseExpr();
    }
    _expectLineEnd('after the extern declaration');
    return ExternDecl(
      _spanFrom(start),
      name,
      levelParams: levelParams,
      params: params,
      type: type,
      leanName: leanName,
      leanModule: leanModule,
      isClass: isClass,
      unfolding: unfolding,
      projectedField: projectedField,
      projectedConstructor: projectedConstructor,
    );
  }

  /// `mutual definition …` or `mutual theorem …` (since 0.53.0): `mutual`
  /// is a soft keyword, as before `inductive`.
  bool _atMutualDeclarationStart() =>
      _current.firstOnLine &&
      _atWord('mutual') &&
      (_peek().kind == TokenKind.kwDefinition ||
          _peek().kind == TokenKind.kwTheorem);

  /// A declaration from its keyword; [mutual] after a `mutual` that started
  /// at [mutualStart], where the declaration's span then starts.
  Declaration _parseDeclaration({bool mutual = false, int? mutualStart}) {
    final keyword = _advance();
    final start = mutualStart ?? keyword.span.start;
    final what = keyword.lexeme;
    final name = _expectIdentifier('after $what');
    switch (keyword.kind) {
      case TokenKind.kwDefinition:
        final params = _parseOptionalParams();
        Expr? resultType;
        if (_accept(TokenKind.implies)) {
          resultType = _parseExpr();
        }
        _expectColon(
          "before the definition's body",
          hints: ['write `definition ${name.name}(…) → Type: body`'],
        );
        // A block body may end with `termination_by` / `decreasing by:`.
        if (_accept(TokenKind.newline)) {
          _expectIndent('with the definition body');
          final body = _parseExpr();
          _expectLineEnd('after the definition body');
          Expr? terminationBy;
          TacticStep? decreasingBy;
          if (_atWord('termination_by')) {
            _advance();
            terminationBy = _parseExpr();
            _expectLineEnd('after termination_by');
          }
          if (_atWord('decreasing') && _peek().kind == TokenKind.kwBy) {
            _advance(); // 'decreasing'
            final step = _parseProofStep();
            if (step is! TacticStep) {
              _fail(
                ParseCodes.expectedProofStep,
                "expected 'by:' after 'decreasing'",
              );
            }
            decreasingBy = step;
            _expectLineEnd('after decreasing by:');
          }
          _expectDedent('after the definition body');
          return DefinitionDecl(
            _spanFrom(start),
            name,
            params: params,
            resultType: resultType,
            body: body,
            terminationBy: terminationBy,
            decreasingBy: decreasingBy,
            mutual: mutual,
          );
        }
        final body = _parseBody('after the definition body');
        return DefinitionDecl(
          _spanFrom(start),
          name,
          params: params,
          resultType: resultType,
          body: body,
          mutual: mutual,
        );

      case TokenKind.kwTheorem:
        final params = _parseOptionalParams();
        _expectColon(
          'after the theorem name',
          hints: ['write `theorem ${name.name}: statement`'],
        );
        if (_at(TokenKind.newline) &&
            _peek().kind == TokenKind.indent &&
            _atWord('given', 2) &&
            _peek(3).kind == TokenKind.colon) {
          return _parseGivenProve(start, name, params, mutual: mutual);
        }
        final statement = _parseBody('after the theorem statement');
        return TheoremDecl(
          _spanFrom(start),
          name,
          params: params,
          statement: statement,
          mutual: mutual,
        );

      case TokenKind.kwAxiom || TokenKind.kwLaw:
        final params = _parseOptionalParams();
        _expectColon('after the $what name');
        final statement = _parseBody('after the $what statement');
        return keyword.kind == TokenKind.kwAxiom
            ? AxiomDecl(
                _spanFrom(start),
                name,
                params: params,
                statement: statement,
              )
            : LawDecl(
                _spanFrom(start),
                name,
                params: params,
                statement: statement,
              );

      case TokenKind.kwProof:
        _expectColon('after the proof name');
        final step = _parseProofBody();
        return ProofDecl(_spanFrom(start), name, step);

      case TokenKind.kwStructure:
        return _parseStructure(start, name);

      case TokenKind.kwInstance:
        return _parseInstance(start, name);

      default:
        throw StateError('not a declaration keyword: ${keyword.kind}');
    }
  }

  /// `given:` / `prove:` form, starting at the NEWLINE after `theorem t:`.
  TheoremDecl _parseGivenProve(
    int start,
    Identifier name,
    List<Binder>? params, {
    bool mutual = false,
  }) {
    _advance(); // NEWLINE
    _advance(); // INDENT
    final givenStart = _advance().span; // 'given'
    _advance(); // ':'
    _expectLineEnd("after 'given:'");
    _expectIndent("after 'given:'");
    final items = <GivenItem>[];
    _parseBlockItems('of the given block', () {
      items.add(_parseGivenItem());
      _expectLineEnd('after the given item');
    });
    if (items.isEmpty) {
      _error(
        ParseCodes.malformedGivenProve,
        givenStart,
        "the 'given:' block is empty",
      );
    }
    if (!_atWord('prove') || _peek().kind != TokenKind.colon) {
      // Reported at `given`, not at the current token: when `prove:` is
      // missing, the current token is usually the next declaration or EOF.
      _error(
        ParseCodes.malformedGivenProve,
        givenStart,
        "this 'given:' block has no 'prove:' block after it",
        hints: [
          "state the goal under 'prove:' at the same indentation as 'given:'",
        ],
      );
      throw const _ParseError();
    }
    _advance(); // 'prove'
    _advance(); // ':'
    final statement = _parseBody("after 'prove:'");
    _expectDedent('after the prove block');
    return TheoremDecl(
      _spanFrom(start),
      name,
      params: params,
      given: items,
      statement: statement,
      mutual: mutual,
    );
  }

  /// A `given:` line: a binder if it has binder shape and fills the whole
  /// line, otherwise an anonymous hypothesis (language spec §4.1).
  GivenItem _parseGivenItem() {
    final start = _current.span.start;
    if (_looksLikeBinder()) {
      final mark = _mark();
      try {
        final binder = _parseBinder(allowUntyped: false);
        if (_at(TokenKind.newline) || _lastKind == TokenKind.dedent) {
          return GivenBinder(_spanFrom(start), binder);
        }
      } on _ParseError {
        // Fall through: reparse the line as a proposition.
      }
      _reset(mark);
    }
    final prop = _parseExpr();
    return GivenHypothesis(_spanFrom(start), prop);
  }

  StructureDecl _parseStructure(
    int start,
    Identifier name, {
    bool isClass = false,
  }) {
    final params = _parseOptionalParams();
    final parents = <Expr>[];
    if (_atWord('extends')) {
      _advance();
      parents.add(_parseExpr());
      while (_accept(TokenKind.comma)) {
        parents.add(_parseExpr());
      }
    }
    _expectColon('after the structure header');
    _expectLineEnd('after the structure header');
    _expectIndent('with the structure fields');
    final fields = <FieldDecl>[];
    final laws = <LawItem>[];
    var sawLaws = false;
    _parseBlockItems('of the structure', () {
      if (_isLawsBlockStart()) {
        final lawsToken = _advance();
        _advance(); // ':'
        if (sawLaws) {
          _error(
            ParseCodes.invalidStructureMember,
            lawsToken.span,
            "a structure has at most one 'laws:' block",
          );
        }
        sawLaws = true;
        _expectLineEnd("after 'laws:'");
        _expectIndent("after 'laws:'");
        _parseBlockItems('of the laws block', () {
          laws.add(_parseLawItem());
          _expectLineEnd('after the law');
        });
        return;
      }
      if (!_at(TokenKind.identifier)) {
        _fail(
          ParseCodes.invalidStructureMember,
          "expected a field 'name: type' or 'laws:', found ${_found()}",
        );
      }
      final fieldStart = _current.span.start;
      final fieldName = _expectIdentifier('as a field name');
      _expectColon(
        'after the field name',
        hints: ['fields are written `name: type`'],
      );
      final type = _parseExpr();
      _expectLineEnd('after the field type');
      fields.add(FieldDecl(_spanFrom(fieldStart), fieldName, type));
    });
    return StructureDecl(
      _spanFrom(start),
      name,
      params: params,
      parents: parents,
      fieldDecls: fields,
      laws: laws,
      isClass: isClass,
    );
  }

  /// `laws:` followed by a line break (a field named `laws` has a type on the
  /// same line instead).
  bool _isLawsBlockStart() =>
      _atWord('laws') &&
      _peek().kind == TokenKind.colon &&
      _peek(2).kind == TokenKind.newline;

  LawItem _parseLawItem() {
    final start = _current.span.start;
    final name = _expectIdentifier('as a law name');
    List<Expr>? args;
    if (_accept(TokenKind.lParen)) {
      args = _parseExprList(TokenKind.rParen);
      _expect(TokenKind.rParen, 'after the law arguments');
    }
    Expr? statement;
    if (_accept(TokenKind.colon)) {
      statement = _parseBlockOrInlineExpr('after the law statement');
    }
    return LawItem(_spanFrom(start), name, args: args, statement: statement);
  }

  InstanceDecl _parseInstance(int start, Identifier name) {
    _expectColon(
      'after the instance name',
      hints: ['write `instance ${name.name}: Structure:`'],
    );
    final target = _parseExpr();
    _expectColon('after the instance target');
    _expectLineEnd('after the instance header');
    _expectIndent('with the instance fields');
    final assignments = <FieldAssignment>[];
    final lawProofs = <LawProof>[];
    _parseBlockItems('of the instance', () {
      if (_isLawsBlockStart()) {
        _advance();
        _advance();
        _expectLineEnd("after 'laws:'");
        _expectIndent("after 'laws:'");
        _parseBlockItems('of the laws block', () {
          final lawStart = _current.span.start;
          final lawName = _expectIdentifier('as a law name');
          _expectColon(
            'after the law name',
            hints: [
              'write `${lawName.name}: strategy automatic` or `${lawName.name}: by: …`',
            ],
          );
          final step = _parseProofBody();
          lawProofs.add(LawProof(_spanFrom(lawStart), lawName, step));
        });
        return;
      }
      final fieldStart = _current.span.start;
      final fieldName = _expectIdentifier('as a field name');
      _expect(
        TokenKind.assign,
        'after the field name',
        code: ParseCodes.invalidStructureMember,
        hints: ['instance fields are written `name := value`'],
      );
      final value = _parseExpr();
      _expectLineEnd('after the field value');
      assignments.add(FieldAssignment(_spanFrom(fieldStart), fieldName, value));
    });
    return InstanceDecl(
      _spanFrom(start),
      name,
      target: target,
      assignments: assignments,
      lawProofs: lawProofs,
    );
  }

  // ---------------------------------------------------------------------
  // Proofs
  // ---------------------------------------------------------------------

  /// A proof step on the same line or in an indented block, through the end
  /// of its line.
  ProofStep _parseProofBody() {
    if (_accept(TokenKind.newline)) {
      _expectIndent('with the proof');
      if (_atStructuredStepStart()) return _parseStructuredProof();
      final step = _parseProofStep();
      _expectLineEnd('after the proof step');
      _expectDedent('after the proof step');
      return step;
    }
    final step = _parseProofStep();
    _expectLineEnd('after the proof step');
    return step;
  }

  /// `[a, b, …]` as a strategy argument value (lists exist nowhere else in
  /// edition 1, so `[` is unambiguous here).
  ListExpr _parseListArgument() {
    final start = _advance().span.start; // '['
    final elements = _parseExprList(TokenKind.rBracket);
    _expect(TokenKind.rBracket, 'to close the list');
    return ListExpr(_spanFrom(start), elements);
  }

  /// The start of a structured proof's step (soft keywords, only at the
  /// start of a proof line): `have name:`, `intro name`, `obtain name ∈`
  /// (or `:`), or `use` followed by a term. A closing step starts with
  /// `strategy`, `by` or `calc`, so none of these is one.
  bool _atStructuredStepStart() =>
      (_atWord('have') &&
          _peek().kind == TokenKind.identifier &&
          _peek(2).kind == TokenKind.colon) ||
      (_atWord('intro') && _peek().kind == TokenKind.identifier) ||
      (_atWord('obtain') &&
          _peek().kind == TokenKind.identifier &&
          (_peek(2).kind == TokenKind.mem ||
              _peek(2).kind == TokenKind.colon)) ||
      (_atWord('use') &&
          _peek().kind != TokenKind.newline &&
          _peek().kind != TokenKind.colon) ||
      (_atWord('suppose') &&
          _peek().kind == TokenKind.identifier &&
          _peek(2).kind == TokenKind.newline);

  /// The block of a [StructuredProof], after its INDENT: its steps
  /// (`have`, `intro`, `obtain`, `use` lines), then optionally one closing
  /// step, then the block's DEDENT.
  StructuredProof _parseStructuredProof() {
    final start = _current.span.start;
    final steps = <StructuredStep>[];
    ProofStep? conclusion;
    _parseBlockItems('of the proof', () {
      if (conclusion != null) {
        _fail(
          ParseCodes.expectedProofStep,
          'the closing step must be the last line of the proof',
          hints: [
            'move the `have`, `intro`, `obtain` and `use` lines above it',
          ],
        );
      }
      if (!_atStructuredStepStart()) {
        conclusion = _parseProofStep();
        _expectLineEnd('after the closing step');
        return;
      }
      steps.add(_parseClaim());
    });
    return StructuredProof(_spanFrom(start), steps, conclusion);
  }

  /// The indented `left:` and `right:` blocks after a `cases` or `split`
  /// line ([what] names it for messages), each a structured proof, through
  /// the block's DEDENT.
  (StructuredProof, StructuredProof) _parseBranches(String what) {
    _expectIndent('with the `left:` and `right:` cases of $what');
    StructuredProof branch(String label) {
      if (!_atWord(label) || _peek().kind != TokenKind.colon) {
        _fail(
          ParseCodes.expectedProofStep,
          'expected `$label:` in $what',
          hints: ['$what is followed by a `left:` block, then a `right:` one'],
        );
      }
      _advance(); // the label
      _expectColon('after `$label`');
      _expectLineEnd('after `$label:`');
      _expectIndent('with the proof of the `$label` case');
      return _parseStructuredProof();
    }

    final left = branch('left');
    while (_accept(TokenKind.newline)) {}
    final right = branch('right');
    while (_accept(TokenKind.newline)) {}
    _expectDedent('after the `right:` case of $what');
    return (left, right);
  }

  /// The blocks of `induction t` on a project inductive type (from
  /// [start], the step's; after the INDENT), one per constructor: `leaf:`,
  /// `node(l, r), ihl, ihr:` (field names in parentheses, then the
  /// induction hypotheses' names after commas), through the block's DEDENT.
  /// Their match with the type's constructors is the elaborator's. For
  /// [_parseInduction], when the first block is not `zero:`.
  StructuralInductionStep _parseStructuralInduction(
    int start,
    Identifier variable, [
    List<InductionCase> parsed = const [],
  ]) {
    // [parsed]: the cases [_parseInduction] read before telling the forms
    // apart (a project type's `zero:`).
    final cases = <InductionCase>[...parsed];
    while (_at(TokenKind.identifier)) {
      final caseStart = _current.span.start;
      final constructor = _expectIdentifier('naming the constructor');
      final bindings = <Identifier>[];
      if (_accept(TokenKind.lParen)) {
        do {
          bindings.add(_expectIdentifier('naming a field'));
        } while (_accept(TokenKind.comma));
        _expect(TokenKind.rParen, 'after the field names');
      }
      final hypotheses = <Identifier>[];
      while (_accept(TokenKind.comma)) {
        hypotheses.add(_expectIdentifier('naming an induction hypothesis'));
      }
      _expectColon('after the case');
      _expectLineEnd('after the case');
      _expectIndent('with the proof of the case');
      final body = _parseStructuredProof();
      cases.add(
        InductionCase(
          _spanFrom(caseStart),
          constructor,
          bindings,
          hypotheses,
          body,
        ),
      );
      while (_accept(TokenKind.newline)) {}
    }
    if (cases.isEmpty) {
      _fail(
        ParseCodes.expectedProofStep,
        "expected a case per constructor after 'induction'",
        hints: ['e.g. `leaf:`, then `node(l, r), ihl, ihr:`'],
      );
    }
    _expectDedent("after the cases of 'induction'");
    return StructuralInductionStep(_spanFrom(start), variable, cases);
  }

  /// The indented blocks after `cases n:` (from [start], the step's): `0:`,
  /// `1:`, …, each numeral the next, then `k + c:` with `c` their number
  /// (at least one numeral), through the block's DEDENT. For
  /// [_parseProofStep].
  ShapeCasesStep _parseShapeCases(int start, Identifier variable) {
    const what = "'cases n:'";
    _expectIndent('with the cases of $what: `0:`, …, then `k + c:`');
    final numerals = <StructuredProof>[];
    while (_at(TokenKind.nat)) {
      final value = _current.value as BigInt;
      if (value != BigInt.from(numerals.length)) {
        _fail(
          ParseCodes.expectedProofStep,
          'expected the case `${numerals.length}:` in $what, found '
          '`$value:`',
          hints: ['the numerals come in order from 0, then `k + c:`'],
        );
      }
      _advance();
      _expectColon('after the case number');
      _expectLineEnd('after the case number');
      _expectIndent('with the proof of the case');
      numerals.add(_parseStructuredProof());
      while (_accept(TokenKind.newline)) {}
    }
    if (numerals.isEmpty || !_at(TokenKind.identifier)) {
      _fail(
        ParseCodes.expectedProofStep,
        'expected `0:` … then `k + c:` in $what',
        hints: ['e.g. `0:`, `1:`, then `k + 2:`'],
      );
    }
    final predecessor = _expectIdentifier('naming the predecessor');
    _expect(TokenKind.plus, 'after the predecessor (`k + c:`)');
    if (!_at(TokenKind.nat) || _current.value != BigInt.from(numerals.length)) {
      _fail(
        ParseCodes.expectedProofStep,
        'expected `${predecessor.name} + ${numerals.length}:` after the '
        'cases 0 … ${numerals.length - 1} of $what',
      );
    }
    _advance();
    _expectColon('after `${predecessor.name} + ${numerals.length}`');
    _expectLineEnd('after the last case');
    _expectIndent('with the proof of the last case');
    final rest = _parseStructuredProof();
    while (_accept(TokenKind.newline)) {}
    _expectDedent('after the last case of $what');
    return ShapeCasesStep(
      _spanFrom(start),
      variable,
      numerals,
      predecessor,
      rest,
    );
  }

  /// The indented `zero:` and `succ k, ih:` blocks after `induction n`
  /// (from [start], the step's), each a structured proof, through the
  /// block's DEDENT. For [_parseProofStep].
  ProofStep _parseInduction(int start, Identifier variable) {
    const what = "'induction'";
    _expectIndent('with the `zero:` and `succ k, ih:` cases of $what');
    void label(String word, String hint) {
      if (!_atWord(word)) {
        _fail(
          ParseCodes.expectedProofStep,
          'expected `$hint` in $what',
          hints: [
            '$what is followed by a `zero:` block, then a `succ k, ih:` one',
          ],
        );
      }
      _advance();
    }

    // Any other first block: a project inductive type's constructors
    // (since 0.34.0).
    if (!_atWord('zero')) return _parseStructuralInduction(start, variable);
    final zeroStart = _current.span.start;
    final zeroName = _expectIdentifier('naming the `zero` case');
    _expectColon('after `zero`');
    _expectLineEnd('after `zero:`');
    _expectIndent('with the proof of the `zero` case');
    final zero = _parseStructuredProof();
    while (_accept(TokenKind.newline)) {}
    // ℕ's form is `succ k, ih:`, the predecessor right after `succ`.
    // Anything else (`succ(k), ih:`, a third block) is a project type with
    // a `zero` constructor (since 0.34.0); its `zero:` is its first case.
    if (!(_atWord('succ') && _peek().kind == TokenKind.identifier)) {
      return _parseStructuralInduction(start, variable, [
        InductionCase(_spanFrom(zeroStart), zeroName, const [], const [], zero),
      ]);
    }
    label('succ', 'succ k, ih:');
    final predecessor = _expectIdentifier("after 'succ'");
    _expect(
      TokenKind.comma,
      'after the predecessor name',
      hints: ['name the predecessor and the hypothesis: `succ k, ih:`'],
    );
    final hypothesis = _expectIdentifier('naming the induction hypothesis');
    _expectColon('after the induction hypothesis name');
    _expectLineEnd('after `succ k, ih:`');
    _expectIndent('with the proof of the `succ` case');
    final succ = _parseStructuredProof();
    while (_accept(TokenKind.newline)) {}
    _expectDedent('after the `succ` case of $what');
    return InductionStep(
      _spanFrom(start),
      variable,
      zero,
      predecessor,
      hypothesis,
      succ,
    );
  }

  /// One step of a structured proof, at its keyword ([_atStructuredStepStart]).
  StructuredStep _parseClaim() {
    final keyword = _current.lexeme;
    final stepStart = _advance().span.start;
    // An indented step under a claim proves it; since 0.30.0 also a
    // structured proof of its own (`use`, `obtain`, … then a closing step).
    ProofStep? justification() {
      if (!_accept(TokenKind.indent)) return null;
      if (_atStructuredStepStart()) return _parseStructuredProof();
      final step = _parseProofStep();
      _expectLineEnd('after the step proving the claim');
      _expectDedent('after the step proving the claim');
      return step;
    }

    switch (keyword) {
      case 'suppose':
        final name = _expectIdentifier("after 'suppose'");
        _expectLineEnd('after the negated goal');
        return SupposeStep(_spanFrom(stepStart), name);
      case 'intro':
        // `intro ε, hε`: the names, comma-separated.
        final names = [_expectIdentifier("after 'intro'")];
        while (_accept(TokenKind.comma)) {
          names.add(_expectIdentifier("after ',' in 'intro'"));
        }
        _expectLineEnd('after the introduced names');
        return IntroStep(_spanFrom(stepStart), names);
      case 'obtain':
        // `obtain x ∈ T, h: P`: the witness and its type, then the fact,
        // in parts since 0.28.0 (`h₁: P₁, h₂: P₂`, their `∧`).
        final witness = _expectIdentifier("after 'obtain'");
        if (!_accept(TokenKind.mem)) {
          _expectColon('after the witness name');
        }
        // Tighter than `,`-free relations: `ℕ`, `Set(ℝ)`, … (as a binder's
        // domain after `∈`).
        final type = _parseExpr(BinaryOperator.relationPower + 1);
        _expect(TokenKind.comma, 'after the witness type');
        final hypotheses = <Identifier>[];
        final statements = <Expr>[];
        do {
          hypotheses.add(_expectIdentifier('naming the obtained fact'));
          _expectColon('after the fact name');
          // A part ends at a top-level `,` (a quantifier's body included).
          statements.add(_parseExpr());
        } while (_accept(TokenKind.comma));
        _expectLineEnd('after the obtained fact');
        // Parsed before the span is taken, so the span covers it.
        final proof = justification();
        return ObtainStep(
          _spanFrom(stepStart),
          witness,
          type,
          hypotheses,
          statements,
          proof,
        );
      case 'use':
        final witness = _parseExpr();
        _expectLineEnd('after the witness');
        return UseStep(_spanFrom(stepStart), witness);
      default:
        // `have h: P`, optionally followed by an indented step proving P.
        final name = _expectIdentifier("after 'have'");
        _expectColon('after the claim name');
        final statement = _parseExpr();
        _expectLineEnd('after the claim');
        // Parsed before the span is taken, so the span covers it.
        final proof = justification();
        return HaveStep(_spanFrom(stepStart), name, statement, proof);
    }
  }

  /// The relations a calculation link may use: transitive ones.
  static const _calcRelations = {
    BinaryOperator.eq,
    BinaryOperator.lt,
    BinaryOperator.le,
    BinaryOperator.gt,
    BinaryOperator.ge,
    BinaryOperator.subset,
    BinaryOperator.divides,
    BinaryOperator.iff,
  };

  /// `calc:` then, indented, the first term and one `op term` line per
  /// link, each optionally followed by an indented step.
  CalcStep _parseCalc() {
    final start = _advance().span.start; // 'calc'
    _expectColon("after 'calc'");
    _expectLineEnd("after 'calc:'");
    _expectIndent('with the calculation');
    Expr? first;
    final links = <CalcLink>[];
    _parseBlockItems('of the calculation', () {
      if (first == null) {
        first = _parseExpr();
        _expectLineEnd('after the first term');
        return;
      }
      final linkStart = _current.span.start;
      final op = binaryOperatorForToken[_current.kind];
      if (op == null || !_calcRelations.contains(op)) {
        _fail(
          ParseCodes.unexpectedToken,
          'expected a relation starting a calculation line, found '
          '${_found()}',
          hints: ['each line after the first is `= term`, `≤ term`, …'],
        );
      }
      _advance();
      final term = _parseExpr(BinaryOperator.calcTermPower(op));
      _expectLineEnd('after the calculation line');
      ProofStep? justification;
      if (_accept(TokenKind.indent)) {
        justification = _parseProofStep();
        _expectLineEnd('after the step proving the line');
        _expectDedent('after the step proving the line');
      }
      links.add(CalcLink(_spanFrom(linkStart), op, term, justification));
    });
    if (first == null || links.isEmpty) {
      _error(
        ParseCodes.expectedProofStep,
        _spanFrom(start),
        'a calculation needs a first term and at least one `op term` line',
      );
      throw const _ParseError();
    }
    return CalcStep(_spanFrom(start), first!, links);
  }

  ProofStep _parseProofStep() {
    final start = _current.span.start;
    if (_atWord('calc') && _peek().kind == TokenKind.colon) {
      return _parseCalc();
    }
    // `cases n:` with nothing after the colon: the shapes of a natural
    // number, one block each (since 0.33.0).
    if (_atWord('cases') &&
        _peek().kind == TokenKind.identifier &&
        _peek(2).kind == TokenKind.colon &&
        _peek(3).kind == TokenKind.newline) {
      _advance(); // 'cases'
      final variable = _expectIdentifier("after 'cases'");
      _expectColon('after the case variable');
      _expectLineEnd("after 'cases n:'");
      return _parseShapeCases(start, variable);
    }
    // `cases h: P ∨ Q` and `split`, each followed by its `left:` and
    // `right:` blocks (since 0.26.0).
    if (_atWord('cases') &&
        _peek().kind == TokenKind.identifier &&
        _peek(2).kind == TokenKind.colon) {
      _advance(); // 'cases'
      final name = _expectIdentifier("after 'cases'");
      _expectColon('after the case name');
      final disjunction = _parseExpr();
      _expectLineEnd('after the disjunction');
      final (left, right) = _parseBranches("'cases'");
      return CasesStep(_spanFrom(start), name, disjunction, left, right);
    }
    if (_atWord('split') && _peek().kind == TokenKind.newline) {
      _advance(); // 'split'
      _expectLineEnd("after 'split'");
      final (left, right) = _parseBranches("'split'");
      return SplitStep(_spanFrom(start), left, right);
    }
    // `induction n`, then its `zero:` and `succ k, ih:` blocks (since
    // 0.31.0).
    if (_atWord('induction') &&
        _peek().kind == TokenKind.identifier &&
        _peek(2).kind == TokenKind.newline) {
      _advance(); // 'induction'
      final variable = _expectIdentifier("after 'induction'");
      _expectLineEnd('after the induction variable');
      return _parseInduction(start, variable);
    }
    // `induction n strong, ih:`, then one block (since 0.32.0).
    if (_atWord('induction') &&
        _peek().kind == TokenKind.identifier &&
        _peek(2).kind == TokenKind.identifier &&
        _peek(2).lexeme == 'strong') {
      _advance(); // 'induction'
      final variable = _expectIdentifier("after 'induction'");
      _advance(); // 'strong'
      _expect(
        TokenKind.comma,
        "after 'strong'",
        hints: ['name the hypothesis: `induction n strong, ih:`'],
      );
      final hypothesis = _expectIdentifier('naming the induction hypothesis');
      _expectColon('after the induction hypothesis name');
      _expectLineEnd('after `induction n strong, ih:`');
      _expectIndent('with the proof of the induction step');
      final body = _parseStructuredProof();
      return StrongInductionStep(_spanFrom(start), variable, hypothesis, body);
    }
    if (_atWord('strategy')) {
      _advance();
      final name = _expectIdentifier("after 'strategy'");
      List<NamedArgument>? args;
      if (_accept(TokenKind.lParen)) {
        args = [];
        if (!_at(TokenKind.rParen)) {
          do {
            final argStart = _current.span.start;
            final argName = _expectIdentifier('as a strategy argument name');
            _expect(
              TokenKind.eq,
              'after the argument name',
              hints: ['strategy arguments are written `name = value`'],
            );
            final value = _at(TokenKind.lBracket)
                ? _parseListArgument()
                : _parseExpr();
            args.add(NamedArgument(_spanFrom(argStart), argName, value));
          } while (_accept(TokenKind.comma));
        }
        _expect(TokenKind.rParen, 'after the strategy arguments');
      }
      return StrategyStep(_spanFrom(start), name, args: args);
    }
    if (_at(TokenKind.kwBy)) {
      final byToken = _advance();
      _expectColon("after 'by'");
      final raw = _expect(TokenKind.rawTactic, "after 'by:'");
      final inline =
          file.lineOf(raw.span.start) == file.lineOf(byToken.span.start);
      return TacticStep(
        _spanFrom(start),
        raw.value as String,
        inline: inline,
        textSpan: raw.span,
      );
    }
    _fail(
      ParseCodes.expectedProofStep,
      "expected 'strategy …' or 'by:', found ${_found()}",
      hints: ['write `strategy automatic` or `by:` followed by Lean tactics'],
    );
  }

  // ---------------------------------------------------------------------
  // Binders and parameters
  // ---------------------------------------------------------------------

  List<Binder>? _parseOptionalParams() {
    if (!_accept(TokenKind.lParen)) return null;
    final params = <Binder>[];
    if (!_at(TokenKind.rParen)) {
      do {
        params.add(
          _at(TokenKind.lBrace)
              ? _parseImplicitBinder()
              : _at(TokenKind.lParen)
              ? _parseExplicitBinder()
              : _parseBinder(allowUntyped: true),
        );
      } while (_accept(TokenKind.comma));
    }
    _expect(TokenKind.rParen, 'after the parameters');
    return params;
  }

  /// `{α, β: Type}` in a parameter list: implicit parameters, inferred at
  /// each use (Lean's `{α : Type}`).
  Binder _parseImplicitBinder() {
    final start = _advance().span.start; // '{'
    final names = [_expectIdentifier('in the implicit parameter')];
    while (_accept(TokenKind.comma)) {
      names.add(_expectIdentifier('in the implicit parameter'));
    }
    // `{n ∈ ℕ}` is accepted too: over a type, `∈` binds like `:`.
    if (!_accept(TokenKind.mem)) {
      _expectColon(
        'after the implicit parameter names',
        hints: ['write `{α: Type}` or `{n ∈ ℕ}`'],
      );
    }
    final domain = _parseExpr();
    _expect(TokenKind.rBrace, 'to close the implicit parameter');
    return Binder(
      _spanFrom(start),
      names,
      BinderKind.typed,
      domain,
      implicit: true,
    );
  }

  /// `{x, y: α}` or `⦃x, y: α⦄` (ASCII `{{x, y: α}}`) after `∀` (since
  /// 0.77.0) or `λ` (since 0.144.0): an implicit or strict-implicit binder
  /// group, Lean's `∀ {x y : α}` / `∀ ⦃x y : α⦄`. Typed always: an implicit
  /// binder's type is written, as in a parameter list; [hint] says how where
  /// it is not. Used by the quantifier loop and [_parseLambda].
  Binder _parseBracedBinder({required String hint}) {
    final start = _current.span.start;
    final unicode = _accept(TokenKind.lStrictBrace);
    final first = unicode ? null : _advance(); // '{'
    // `{{` in binder position is the strict form; a set never starts here.
    // The two braces adjacent, as one ASCII token would be (`{ {x: α} }`
    // is no spelling of `⦃x: α⦄`).
    final ascii =
        first != null &&
        _at(TokenKind.lBrace) &&
        _current.span.start == first.span.end;
    if (ascii) _advance();
    final strict = unicode || ascii;
    final names = [_expectIdentifier('in the implicit binder')];
    while (_accept(TokenKind.comma)) {
      names.add(_expectIdentifier('in the implicit binder'));
    }
    _expectColon('after the implicit binder names', hints: [hint]);
    final domain = _parseExpr();
    if (unicode) {
      _expect(TokenKind.rStrictBrace, "to close the '⦃' binder");
    } else {
      final close = _expect(TokenKind.rBrace, 'to close the implicit binder');
      if (ascii) {
        // `}}` adjacent too, as `{{`.
        if (!_at(TokenKind.rBrace) || _current.span.start != close.span.end) {
          _fail(
            ParseCodes.invalidBinder,
            "expected '}}' to close the '{{' binder, found ${_found()}",
          );
        }
        _advance();
      }
    }
    return Binder(
      _spanFrom(start),
      names,
      BinderKind.typed,
      domain,
      implicit: true,
      strict: strict,
    );
  }

  /// `(s: Setoid(α))` in a parameter list (since 0.77.0): an explicit
  /// parameter, passed by the caller even where its type is a class (a
  /// binder of a class type is otherwise an instance). Lean's `(s : Setoid
  /// α)`. A `(` never began a parameter before. Used by
  /// [_parseOptionalParams], at a `(` where a parameter starts, and (since
  /// 0.94.0) by [_parseQuantifier] for a `∀`'s binder, `∀ (h: C(α)):`.
  ///
  /// [what] names it in error messages: `parameter`, or `binder` for a
  /// quantifier's (with its own hint).
  Binder _parseExplicitBinder({String what = 'parameter'}) {
    final start = _advance().span.start; // '('
    final names = [_expectIdentifier('in the explicit $what')];
    while (_accept(TokenKind.comma)) {
      names.add(_expectIdentifier('in the explicit $what'));
    }
    _expectColon(
      'after the explicit $what names',
      hints: [
        what == 'binder'
            ? 'write `∀ (h: Nonempty(α)): P`'
            : 'write `(s: Setoid(α))`',
      ],
    );
    final domain = _parseExpr();
    _expect(TokenKind.rParen, 'to close the explicit $what');
    return Binder(
      _spanFrom(start),
      names,
      BinderKind.typed,
      domain,
      explicit: true,
    );
  }

  /// Whether the tokens ahead have binder shape: `ident (, ident)* (∈|:)`.
  bool _looksLikeBinder() {
    var i = 0;
    if (_peek(i).kind != TokenKind.identifier) return false;
    i++;
    while (_peek(i).kind == TokenKind.comma &&
        _peek(i + 1).kind == TokenKind.identifier) {
      i += 2;
    }
    final k = _peek(i).kind;
    return k == TokenKind.mem || k == TokenKind.colon;
  }

  /// `a, b ∈ D`, `x: T` or (if [allowUntyped]) `x`.
  ///
  /// In a list of binder groups (`a ∈ ℕ, b: ℝ`), names after a comma join the
  /// current group only until a domain is seen; the caller loops on commas
  /// for further groups.
  Binder _parseBinder({required bool allowUntyped}) {
    final start = _current.span.start;
    final names = [_expectIdentifier('in the binder')];
    while (_at(TokenKind.comma) && _peek().kind == TokenKind.identifier) {
      // `a, b ∈ S`: another name of this group — unless what follows is a
      // new group, which we cannot know yet; groups are only split after a
      // domain, so keep collecting names.
      _advance();
      names.add(_expectIdentifier('in the binder'));
    }
    if (_accept(TokenKind.mem)) {
      final domain = _parseExpr(membershipDomainPower);
      return Binder(_spanFrom(start), names, BinderKind.membership, domain);
    }
    if (_accept(TokenKind.colon)) {
      final domain = _parseExpr();
      return Binder(_spanFrom(start), names, BinderKind.typed, domain);
    }
    if (!allowUntyped) {
      _fail(
        ParseCodes.invalidBinder,
        "expected '∈' or ':' after the bound names, found ${_found()}",
      );
    }
    return Binder(_spanFrom(start), names, BinderKind.untyped, null);
  }

  // ---------------------------------------------------------------------
  // Expressions
  // ---------------------------------------------------------------------

  /// An expression on the same line, or an indented block holding exactly
  /// one expression. Does not consume the end of the enclosing line.
  Expr _parseBlockOrInlineExpr(String context) {
    if (_accept(TokenKind.newline)) {
      _expectIndent(context);
      final e = _parseExpr();
      _expectLineEnd(context);
      _expectDedent(context);
      return e;
    }
    return _parseExpr();
  }

  /// [_parseBlockOrInlineExpr] followed by the end of the line.
  Expr _parseBody(String context) {
    final e = _parseBlockOrInlineExpr(context);
    _expectLineEnd(context);
    return e;
  }

  /// The entries of `f{…}` up to its `}`: the instances, then (since
  /// 0.82.0) implicit arguments by name, `motive := m`. A name is followed
  /// by `:=`, which no expression starts with, so one token of lookahead
  /// tells them apart. An instance after a named argument is an error: the
  /// instances fill parameters in order, the names say which.
  (List<Expr>, List<NamedArgument>) _parseInstanceArgs() {
    final instances = <Expr>[];
    final named = <NamedArgument>[];
    if (_at(TokenKind.rBrace)) return (instances, named);
    do {
      if (_at(TokenKind.identifier) && _peek().kind == TokenKind.assign) {
        final argStart = _current.span.start;
        final name = _expectIdentifier('before :=');
        _advance();
        final value = _parseExpr();
        named.add(NamedArgument(_spanFrom(argStart), name, value));
      } else {
        final instance = _parseExpr();
        if (named.isNotEmpty) {
          _error(
            ParseCodes.unexpectedToken,
            instance.span,
            'an instance follows the named arguments: give the instances '
            'first, `f{i, x := v}`',
          );
        }
        instances.add(instance);
      }
    } while (_accept(TokenKind.comma));
    return (instances, named);
  }

  List<Expr> _parseExprList(TokenKind closer) {
    final items = <Expr>[];
    if (_at(closer)) return items;
    do {
      items.add(_parseExpr());
    } while (_accept(TokenKind.comma));
    return items;
  }

  /// Pratt loop: parses an expression whose infix operators all bind at
  /// least as tightly as [minPower].
  Expr _parseExpr([int minPower = 0]) {
    final start = _current.span.start;
    var left = _parsePrefix();
    while (true) {
      // `a ≡ b (mod n)`: a relation, so it binds like `=`.
      if (_at(TokenKind.congruent) &&
          BinaryOperator.relationPower >= minPower) {
        _advance();
        final outer = _inCongruenceRight;
        _inCongruenceRight = true;
        final Expr right;
        try {
          right = _parseExpr(BinaryOperator.relationPower + 1);
        } finally {
          _inCongruenceRight = outer;
        }
        if (!_atModulus()) {
          _fail(
            ParseCodes.unexpectedToken,
            "expected '(mod n)' after the congruence, found ${_found()}",
            hints: ['write `a ≡ b (mod n)`'],
          );
        }
        _advance(); // '('
        _advance(); // 'mod'
        // The modulus is a fresh expression, not a congruence's right side.
        final outerMod = _inCongruenceRight;
        _inCongruenceRight = false;
        final Expr modulus;
        try {
          modulus = _parseExpr();
        } finally {
          _inCongruenceRight = outerMod;
        }
        _expect(TokenKind.rParen, 'after the modulus');
        left = CongruenceExpr(_spanFrom(start), left, right, modulus);
        continue;
      }
      final op = binaryOperatorForToken[_current.kind];
      if (op == null || op.bindingPower < minPower) break;
      final opToken = _advance();
      final rightPower = switch (op.associativity) {
        Associativity.right => op.bindingPower,
        Associativity.left || Associativity.none => op.bindingPower + 1,
      };
      final right = _parseExpr(rightPower);
      left = BinaryExpr(_spanFrom(start), op, left, right);
      if (op.associativity == Associativity.none) {
        var next = binaryOperatorForToken[_current.kind];
        // `a < b ≤ c`: relations pointing the same way chain into one
        // node, each link sharing its left operand with the previous
        // link's right one. Anything else falls through to the error.
        var direction = _chainDirection(op);
        bool continuesChain(BinaryOperator? n) {
          if (n == null || direction == null) return false;
          final d = _chainDirection(n);
          if (d == null) return false;
          return d == 0 || direction == 0 || d == direction;
        }

        if (continuesChain(next)) {
          final operands = [(left as BinaryExpr).left, right];
          final ops = [op];
          while (continuesChain(next)) {
            final d = _chainDirection(next!)!;
            if (direction == 0) direction = d;
            _advance();
            ops.add(next);
            operands.add(_parseExpr(rightPower));
            next = binaryOperatorForToken[_current.kind];
          }
          left = RelationChainExpr(_spanFrom(start), operands, ops);
        }
        if (next != null && next.bindingPower == op.bindingPower) {
          _error(
            ParseCodes.chainedRelation,
            _current.span,
            op.isRelation
                ? "relations cannot be chained: '${opToken.lexeme}' followed by '${_current.lexeme}'"
                : "'${opToken.lexeme}' is not associative; add parentheses",
            hints: [
              if (op.isRelation)
                'only `< ≤ =` or `> ≥ =` chain (all one way); otherwise '
                    'write a conjunction, e.g. `0 < x ∧ x > y`'
              else
                'write `(a ↔ b) ↔ c` or `a ↔ (b ↔ c)`',
            ],
          );
          // Keep parsing as if left-nested so later errors are still found.
        }
      }
    }
    return left;
  }

  /// How [op] may take part in a relation chain: `+1` for `< ≤`, `-1` for
  /// `> ≥`, `0` for `=` (fits either direction), `null` if it cannot chain
  /// (`≠ ∈ ∉ ⊆ ∣`: `a ≠ b ≠ c` does not say `a ≠ c`, so it is not sugar
  /// mathematicians read the same way).
  static int? _chainDirection(BinaryOperator op) => switch (op) {
    BinaryOperator.lt || BinaryOperator.le => 1,
    BinaryOperator.gt || BinaryOperator.ge => -1,
    BinaryOperator.eq => 0,
    _ => null,
  };

  Expr _parsePrefix() {
    final start = _current.span.start;
    switch (_current.kind) {
      case TokenKind.not:
        _advance();
        final operand = _parseExpr(UnaryOperator.not.bindingPower);
        return UnaryExpr(_spanFrom(start), UnaryOperator.not, operand);
      case TokenKind.minus:
        _advance();
        final operand = _parseExpr(UnaryOperator.neg.bindingPower);
        return UnaryExpr(_spanFrom(start), UnaryOperator.neg, operand);
      case TokenKind.forall || TokenKind.exists || TokenKind.existsUnique:
        return _parseQuantifier();
      case TokenKind.lambda:
        return _parseLambda();
      case TokenKind.kwIf:
        _advance();
        final cond = _parseExpr();
        _expect(TokenKind.kwThen, 'after the condition');
        final thenBranch = _parseExpr();
        _expect(TokenKind.kwElse, "after the 'then' branch");
        final elseBranch = _parseExpr();
        return IfExpr(_spanFrom(start), cond, thenBranch, elseBranch);
      case TokenKind.kwMatch:
        return _parseMatch();
      case TokenKind.bigProd || TokenKind.bigSum:
        return _parseBigOperator();
      case TokenKind.identifier when _atBigOperatorWord():
        return _parseBigOperator();
      case TokenKind.identifier when _atLetStart():
        return _parseLet();
      default:
        return _parsePostfix(_parseAtom());
    }
  }

  /// `prod x ∈ S:` / `sum x ∈ S:` — the ASCII spellings of `∏` / `∑`, soft
  /// keywords (§10: no new hard keywords in edition 1). A name directly
  /// followed by another name never occurs otherwise in an expression, so
  /// `prod x ∈ …` is unambiguous while `prod` stays a usable name.
  bool _atBigOperatorWord() =>
      (_atWord('prod') || _atWord('sum')) &&
      _peek().kind == TokenKind.identifier &&
      _peek(2).kind == TokenKind.mem;

  /// `let x :=` or `let x:` — a soft keyword: a name followed by `:=` or
  /// `:` never starts an expression otherwise.
  bool _atLetStart() =>
      _atWord('let') &&
      _peek().kind == TokenKind.identifier &&
      (_peek(2).kind == TokenKind.assign || _peek(2).kind == TokenKind.colon);

  /// `let x := value: body` / `let x: T := value: body`.
  LetExpr _parseLet() {
    final start = _advance().span.start; // 'let'
    final name = _expectIdentifier("after 'let'");
    Expr? type;
    if (_accept(TokenKind.colon)) type = _parseExpr();
    _expect(
      TokenKind.assign,
      'after the let name',
      hints: ['write `let x := value: body`'],
    );
    final value = _parseExpr();
    _expectColon('before the let body');
    final body = _parseBlockOrInlineExpr('as the let body');
    return LetExpr(_spanFrom(start), name, type, value, body);
  }

  /// `∏ x ∈ S: body` (body extends as far right as possible, like `∀`).
  Expr _parseBigOperator() {
    final t = _advance();
    final start = t.span.start;
    final op = t.kind == TokenKind.bigProd || t.lexeme == 'prod'
        ? BigOperator.prod
        : BigOperator.sum;
    final binderStart = _current.span.start;
    final name = _expectIdentifier('after ${op.symbol}');
    _expect(
      TokenKind.mem,
      'after the bound variable',
      hints: ['write `${op.symbol} x ∈ S: …` with S a finite set'],
    );
    final domain = _parseExpr(membershipDomainPower);
    final binder = Binder(
      _spanFrom(binderStart),
      [name],
      BinderKind.membership,
      domain,
    );
    _expectColon('before the ${op.symbol} body');
    final body = _parseBlockOrInlineExpr('as the ${op.symbol} body');
    return BigOperatorExpr(_spanFrom(start), op, binder, body);
  }

  /// While parsing the right side of a congruence: only there can `(mod n)`
  /// end the expression instead of starting a call (`gcd(mod, n)` elsewhere
  /// is an ordinary call with a variable named `mod`).
  bool _inCongruenceRight = false;

  /// `(mod n` — the modulus of a congruence `a ≡ b (mod n)`. `mod` is a
  /// soft keyword only here, and only when a modulus follows it: `(mod, …`,
  /// `(mod)` or `(mod + 1` are a variable named `mod`.
  bool _atModulus() {
    if (!(_at(TokenKind.lParen) &&
        _peek().kind == TokenKind.identifier &&
        _peek().lexeme == 'mod')) {
      return false;
    }
    final after = _peek(2).kind;
    return after != TokenKind.comma &&
        after != TokenKind.rParen &&
        binaryOperatorForToken[after] == null;
  }

  Expr _parsePostfix(Expr atom) {
    final start = atom.span.start;
    var e = atom;
    while (true) {
      // `b (mod n)` ends a congruence: that `(` is not a call.
      if (_inCongruenceRight && _atModulus()) return e;
      if (_accept(TokenKind.lParen)) {
        // Arguments are not the congruence's right side.
        final outer = _inCongruenceRight;
        _inCongruenceRight = false;
        final args = _parseExprList(TokenKind.rParen);
        _inCongruenceRight = outer;
        _expect(TokenKind.rParen, 'after the arguments');
        e = CallExpr(_spanFrom(start), e, args);
      } else if (_accept(TokenKind.lBrace)) {
        // `f{i}`: explicit instance arguments (since 0.75.0). A `{` never
        // followed an expression before (a set is not applied by
        // juxtaposition), so no earlier reading changes.
        final outer = _inCongruenceRight;
        _inCongruenceRight = false;
        final (instances, named) = _parseInstanceArgs();
        _inCongruenceRight = outer;
        if (instances.isEmpty && named.isEmpty) {
          _fail(
            ParseCodes.expectedExpression,
            "expected an instance between '{' and '}', found ${_found()}",
          );
        }
        _expect(TokenKind.rBrace, 'after the instances');
        e = InstanceArgsExpr(_spanFrom(start), e, instances, named: named);
      } else if (_accept(TokenKind.bang)) {
        e = FactorialExpr(_spanFrom(start), e);
      } else if (_accept(TokenKind.lBracket)) {
        final index = _parseExpr();
        _expect(TokenKind.rBracket, 'after the index');
        e = IndexExpr(_spanFrom(start), e, index);
      } else if (_at(TokenKind.dot)) {
        _advance();
        if (_at(TokenKind.nat)) {
          // `p.1` — a numeric projection is a field named by its index.
          final t = _advance();
          e = FieldAccessExpr(
            _spanFrom(start),
            e,
            Identifier(t.span, t.lexeme),
          );
        } else if (_accept(TokenKind.lBrace)) {
          // `Cardinal.{u}`: stated universe levels (since 0.142.0). Nothing
          // but a name or a number followed a `.` before.
          final outer = _inCongruenceRight;
          _inCongruenceRight = false;
          final levels = _parseExprList(TokenKind.rBrace);
          _inCongruenceRight = outer;
          if (levels.isEmpty) {
            _fail(
              ParseCodes.expectedExpression,
              "expected a universe level between '.{' and '}'",
              hints: ['write `Cardinal.{u}`, or leave the braces out'],
            );
          }
          _expect(TokenKind.rBrace, 'after the universe levels');
          e = UniverseLevelsExpr(_spanFrom(start), e, levels);
        } else {
          final field = _expectIdentifier("after '.'");
          e = FieldAccessExpr(_spanFrom(start), e, field);
        }
      } else {
        return e;
      }
    }
  }

  Expr _parseAtom() {
    final t = _current;
    switch (t.kind) {
      case TokenKind.identifier:
        _advance();
        return NameExpr(t.span, t.lexeme);
      case TokenKind.nat:
        _advance();
        return NatLiteral(t.span, t.value as BigInt);
      case TokenKind.decimal:
        _advance();
        return DecimalLiteral(t.span, t.value as String);
      case TokenKind.string:
        _advance();
        return StringLiteral(t.span, t.value as String);
      case TokenKind.duration:
        _advance();
        final (amount, unit) = t.value as (BigInt, DurationUnit);
        return DurationLiteral(t.span, amount, unit);
      case TokenKind.kwTrue || TokenKind.kwFalse:
        _advance();
        return BoolLiteral(t.span, t.kind == TokenKind.kwTrue);
      case TokenKind.lParen:
        return _parseParenthesized();
      case TokenKind.lBrace:
        return _parseBraces();
      // `⦃x: α⦄ → β` (since 0.79.0): a strict-implicit Π, the only
      // expression `⦃` starts.
      case TokenKind.lStrictBrace:
        final open = _advance();
        final pi = _tryImplicitPi(open.span.start, strict: true, ascii: false);
        if (pi != null) return pi;
        _fail(
          ParseCodes.invalidBinder,
          "expected '⦃x: α⦄ → β', found ${_found()}",
        );
      // `[i: C] → β` (since 0.109.0): a Π type over an instance, the only
      // expression `[` starts (as an atom; after one, `a[i]` indexes).
      case TokenKind.lBracket:
        return _parseInstancePi();
      // `@h` (since 0.152.0): a variable with no argument filled in.
      case TokenKind.atSign:
        _advance();
        final name = _expectIdentifier("after '@'");
        return AllArgumentsExpr(
          _spanFrom(t.span.start),
          NameExpr(name.span, name.name),
        );
      case TokenKind.bar:
        _advance();
        final operand = _parseExpr();
        _expect(TokenKind.bar, 'to close the absolute value');
        return AbsExpr(_spanFrom(t.span.start), operand);
      default:
        _fail(
          ParseCodes.expectedExpression,
          'expected an expression, found ${_found()}',
        );
    }
  }

  /// `( … )`: grouping, tuple, type ascription, or a dependent Π/Σ binder.
  Expr _parseParenthesized() {
    final start = _advance().span.start; // '('
    // `(x, y: A) → B` / `(x: A) × B` / `(x: A)` ascription.
    if (_looksLikeTypedBinderGroup()) {
      final binderStart = _current.span.start;
      final names = [_expectIdentifier('in the binder')];
      while (_accept(TokenKind.comma)) {
        names.add(_expectIdentifier('in the binder'));
      }
      _advance(); // ':'
      final type = _parseExpr();
      final binder = Binder(
        _spanFrom(binderStart),
        names,
        BinderKind.typed,
        type,
      );
      _expect(TokenKind.rParen, 'after the binder');
      if (_at(TokenKind.implies) || _at(TokenKind.product)) {
        final kind = _at(TokenKind.implies)
            ? DependentKind.pi
            : DependentKind.sigma;
        final power = kind == DependentKind.pi
            ? BinaryOperator.implies.bindingPower
            : BinaryOperator.product.bindingPower;
        _advance();
        final body = _parseExpr(power);
        return DependentTypeExpr(_spanFrom(start), kind, binder, body);
      }
      if (names.length == 1) {
        return AscriptionExpr(
          _spanFrom(start),
          NameExpr(names.single.span, names.single.name),
          type,
        );
      }
      _error(
        ParseCodes.invalidBinder,
        binder.span,
        'a parenthesised binder with several names must be followed by '
        "'→' or '×'",
        hints: ['for a type ascription, name a single expression: `(x : T)`'],
      );
      throw const _ParseError();
    }
    final first = _parseExpr();
    if (_accept(TokenKind.colon)) {
      final type = _parseExpr();
      _expect(TokenKind.rParen, 'after the type ascription');
      return AscriptionExpr(_spanFrom(start), first, type);
    }
    if (_at(TokenKind.comma)) {
      final elements = [first];
      while (_accept(TokenKind.comma)) {
        elements.add(_parseExpr());
      }
      _expect(TokenKind.rParen, 'after the tuple');
      return TupleExpr(_spanFrom(start), elements);
    }
    _expect(TokenKind.rParen, 'to close the parenthesis');
    return first;
  }

  /// `ident (, ident)* :` right after `(`.
  bool _looksLikeTypedBinderGroup() {
    var i = 0;
    if (_peek(i).kind != TokenKind.identifier) return false;
    i++;
    while (_peek(i).kind == TokenKind.comma &&
        _peek(i + 1).kind == TokenKind.identifier) {
      i += 2;
    }
    return _peek(i).kind == TokenKind.colon;
  }

  /// After `{` (and, [ascii], `{{`) or `⦃`: `x, y: α}` (`}}`, `⦄`) `→ β`,
  /// an implicit or ([strict]) strict-implicit Π type (since 0.79.0), as
  /// `(x: α) → β` is an explicit one; Lean's `{x : α} → β`. Null (the
  /// caller resets) when the tokens are not that: a set builder's binder,
  /// or no `→` after the closing brace. Used by [_parseBraces] and, for
  /// `⦃`, by [_parseAtom].
  Expr? _tryImplicitPi(int start, {required bool strict, required bool ascii}) {
    if (!_looksLikeBinder()) return null;
    final names = [_expectIdentifier('in the implicit binder')];
    while (_accept(TokenKind.comma)) {
      names.add(_expectIdentifier('in the implicit binder'));
    }
    if (!_accept(TokenKind.colon)) return null;
    final type = _parseExpr();
    final close = strict && !ascii ? TokenKind.rStrictBrace : TokenKind.rBrace;
    if (!_at(close)) return null;
    final first = _advance();
    if (ascii) {
      if (!_at(TokenKind.rBrace) || _current.span.start != first.span.end) {
        return null;
      }
      _advance();
    }
    if (!_at(TokenKind.implies)) return null;
    _advance();
    final binder = Binder(
      _spanFrom(start),
      names,
      BinderKind.typed,
      type,
      implicit: true,
      strict: strict,
    );
    final body = _parseExpr(BinaryOperator.implies.bindingPower);
    return DependentTypeExpr(_spanFrom(start), DependentKind.pi, binder, body);
  }

  /// `[i: C] → β` (since 0.109.0), at its `[`: a Π type whose binder is an
  /// instance one, Lean's `[i : C] → β` (instance search fills it at a
  /// use, as a declaration's instance parameter). One name only, as Lean
  /// binds one instance per brackets. Used by [_parseAtom].
  Expr _parseInstancePi() {
    final start = _advance().span.start; // '['
    final name = _expectIdentifier('in the instance binder');
    _expect(TokenKind.colon, "after the instance binder's name");
    final type = _parseExpr();
    _expect(TokenKind.rBracket, 'to close the instance binder');
    if (!_at(TokenKind.implies)) {
      _fail(
        ParseCodes.invalidBinder,
        "expected '→' after '[${name.name}: …]', found ${_found()}",
      );
    }
    _advance();
    final binder = Binder(
      _spanFrom(start),
      [name],
      BinderKind.typed,
      type,
      instance: true,
    );
    final body = _parseExpr(BinaryOperator.implies.bindingPower);
    return DependentTypeExpr(_spanFrom(start), DependentKind.pi, binder, body);
  }

  /// `{}`, `{a, b}`, `{x ∈ S | P}` / `{x | P}` / `{x: T | P}`, or the image
  /// `{f(x) | x ∈ S}`; since 0.79.0 also an implicit Π type, `{x: α} → β`
  /// or `{{x: α}} → β` ([_tryImplicitPi]).
  Expr _parseBraces() {
    final open = _advance(); // '{'
    final start = open.span.start;
    if (_accept(TokenKind.rBrace)) {
      return SetLiteralExpr(_spanFrom(start), const []);
    }
    // `{{x: α}} → β` (since 0.79.0): the ASCII strict-implicit Π, the two
    // braces adjacent as in a `∀` binder. A set of a set builder needs a
    // `|`, so `{{x: α}}` read nothing before.
    if (_at(TokenKind.lBrace) && _current.span.start == open.span.end) {
      final mark = _mark();
      _advance();
      try {
        final pi = _tryImplicitPi(start, strict: true, ascii: true);
        if (pi != null) return pi;
      } on _ParseError {
        // Not this form; read on as a set.
      }
      _reset(mark);
    }
    final looksLikeBuilder =
        _looksLikeBinder() ||
        (_at(TokenKind.identifier) && _peek().kind == TokenKind.bar);
    if (looksLikeBuilder) {
      // `{x: α} → β` (since 0.79.0): an implicit Π. A set builder's binder
      // is followed by `|`, never by `}` then `→`.
      final mark = _mark();
      try {
        final pi = _tryImplicitPi(start, strict: false, ascii: false);
        if (pi != null) return pi;
      } on _ParseError {
        // Not this form; read on as a builder or a set.
      }
      _reset(mark);
    }
    if (looksLikeBuilder) {
      final mark = _mark();
      try {
        final binder = _parseBinder(allowUntyped: true);
        if (_accept(TokenKind.bar)) {
          final predicate = _parseExpr();
          _expect(TokenKind.rBrace, 'to close the set');
          return SetBuilderExpr(_spanFrom(start), binder, predicate);
        }
      } on _ParseError {
        // Not a builder after all; reparse as a literal.
      }
      _reset(mark);
    }
    final first = _parseExpr();
    if (_accept(TokenKind.bar)) {
      // `{f(x) | x ∈ S}`: `|` after a whole expression (a builder's binder
      // was ruled out above) can only start the image's binder.
      final binderStart = _current.span.start;
      final name = _expectIdentifier('after `|` in a set image');
      _expect(
        TokenKind.mem,
        'after the bound variable',
        hints: ['write `{f(x) | x ∈ S}` with S a set or finite set'],
      );
      final domain = _parseExpr(membershipDomainPower);
      final binder = Binder(
        _spanFrom(binderStart),
        [name],
        BinderKind.membership,
        domain,
      );
      _expect(TokenKind.rBrace, 'to close the set image');
      return SetImageExpr(_spanFrom(start), first, binder);
    }
    final elements = [first];
    while (_accept(TokenKind.comma)) {
      elements.add(_parseExpr());
    }
    _expect(TokenKind.rBrace, 'to close the set');
    return SetLiteralExpr(_spanFrom(start), elements);
  }

  /// `∀ binders: body`, deciding for each `x: E` whether `E` was a type or
  /// already the body (language spec §5.2).
  Expr _parseQuantifier() {
    final qToken = _advance();
    final start = qToken.span.start;
    final quantifier = switch (qToken.kind) {
      TokenKind.forall => Quantifier.forall,
      TokenKind.exists => Quantifier.exists,
      _ => Quantifier.existsUnique,
    };
    final binders = <Binder>[];
    while (true) {
      // `∀ {x: α}:` and `∀ ⦃x: α⦄:` (since 0.77.0): implicit binders. A
      // `{` never began a binder before.
      if (quantifier == Quantifier.forall &&
          (_at(TokenKind.lBrace) || _at(TokenKind.lStrictBrace))) {
        binders.add(
          _parseBracedBinder(hint: 'write `∀ {x: α}: P` or `∀ ⦃x: α⦄: P`'),
        );
        if (_accept(TokenKind.comma)) continue;
        _expectColon('before the quantifier body');
        break;
      }
      // `∀ (h: C(α)):` (since 0.94.0): an explicit binder whose type is a
      // class, as in a parameter list (Lean's `∀ (h : Nonempty α), P`);
      // bare, `∀ h: C(α):` is an instance binder. A `(` never began a
      // binder before.
      if (quantifier == Quantifier.forall && _at(TokenKind.lParen)) {
        binders.add(_parseExplicitBinder(what: 'binder'));
        if (_accept(TokenKind.comma)) continue;
        _expectColon('before the quantifier body');
        break;
      }
      final binderStart = _current.span.start;
      final names = [_expectIdentifier('after ${quantifier.symbol}')];
      while (_at(TokenKind.comma) && _peek().kind == TokenKind.identifier) {
        _advance();
        names.add(_expectIdentifier('in the binder'));
      }
      if (_accept(TokenKind.mem)) {
        final domain = _parseExpr(membershipDomainPower);
        binders.add(
          Binder(_spanFrom(binderStart), names, BinderKind.membership, domain),
        );
        if (_accept(TokenKind.comma)) continue;
        _expectColon('before the quantifier body');
        break;
      }
      // `∀ ε > 0:` / `∃ p ≥ n:` — Lean's binder predicates.
      final relation = binaryOperatorForToken[_current.kind];
      if (relation != null && Binder.relations.contains(relation)) {
        _advance();
        final bound = _parseExpr(membershipDomainPower);
        binders.add(
          Binder(
            _spanFrom(binderStart),
            names,
            BinderKind.relation,
            bound,
            relation: relation,
          ),
        );
        if (_accept(TokenKind.comma)) continue;
        _expectColon('before the quantifier body');
        break;
      }
      if (_accept(TokenKind.colon)) {
        if (_at(TokenKind.newline)) {
          // `∀ x:` then a body block: untyped binder.
          binders.add(
            Binder(_spanFrom(binderStart), names, BinderKind.untyped, null),
          );
          final body = _parseBlockOrInlineExpr('as the quantifier body');
          return QuantifierExpr(_spanFrom(start), quantifier, binders, body);
        }
        final binderEnd = _lastEnd;
        final e = _parseExpr();
        if (_at(TokenKind.colon) || _at(TokenKind.comma)) {
          binders.add(
            Binder(_spanFrom(binderStart), names, BinderKind.typed, e),
          );
          if (_accept(TokenKind.comma)) continue;
          _advance(); // ':'
          break;
        }
        // `e` was the body; the names are untyped.
        binders.add(
          Binder(
            file.span(binderStart, binderEnd),
            names,
            BinderKind.untyped,
            null,
          ),
        );
        return QuantifierExpr(_spanFrom(start), quantifier, binders, e);
      }
      _fail(
        ParseCodes.invalidBinder,
        "expected '∈', ':' or ',' after the bound names, found ${_found()}",
      );
    }
    final body = _parseBlockOrInlineExpr('as the quantifier body');
    return QuantifierExpr(_spanFrom(start), quantifier, binders, body);
  }

  Expr _parseLambda() {
    final start = _advance().span.start;
    final binders = <Binder>[];
    do {
      // `λ {x: α} ↦` and `λ ⦃x: α⦄ ↦` (since 0.144.0): an implicit binder,
      // Lean's `fun {x : α} => …`. A `{` never began a binder before.
      if (_at(TokenKind.lBrace) || _at(TokenKind.lStrictBrace)) {
        binders.add(
          _parseBracedBinder(hint: 'write `λ {x: α} ↦ b` or `λ ⦃x: α⦄ ↦ b`'),
        );
        continue;
      }
      final binderStart = _current.span.start;
      final names = [_expectIdentifier('after λ')];
      while (_at(TokenKind.comma) && _peek().kind == TokenKind.identifier) {
        _advance();
        names.add(_expectIdentifier('in the binder'));
      }
      if (_accept(TokenKind.mem)) {
        final domain = _parseExpr(membershipDomainPower);
        binders.add(
          Binder(_spanFrom(binderStart), names, BinderKind.membership, domain),
        );
      } else if (_accept(TokenKind.colon)) {
        final domain = _parseExpr();
        binders.add(
          Binder(_spanFrom(binderStart), names, BinderKind.typed, domain),
        );
      } else {
        binders.add(
          Binder(_spanFrom(binderStart), names, BinderKind.untyped, null),
        );
      }
    } while (_accept(TokenKind.comma));
    _expect(
      TokenKind.mapsTo,
      'before the λ body',
      hints: ['write `λ x ↦ body` (or `fun x => body`)'],
    );
    final body = _parseBlockOrInlineExpr('as the λ body');
    return LambdaExpr(_spanFrom(start), binders, body);
  }

  Expr _parseMatch() {
    final start = _advance().span.start;
    final scrutinees = [_parseExpr()];
    while (_accept(TokenKind.comma)) {
      scrutinees.add(_parseExpr());
    }
    _expectColon('after the match scrutinee');
    _expectLineEnd('after the match header');
    _expectIndent('with the match arms');
    final arms = <MatchArm>[];
    _parseBlockItems('of the match', () {
      final armStart = _current.span.start;
      final pattern = _parseExpr();
      _expect(
        TokenKind.mapsTo,
        'after the pattern',
        hints: ['match arms are written `pattern ↦ result`'],
      );
      final body = _parseBlockOrInlineExpr('as the match arm');
      arms.add(MatchArm(_spanFrom(armStart), pattern, body));
      _expectLineEnd('after the match arm');
    });
    if (arms.isEmpty) {
      _fail(ParseCodes.expectedExpression, 'a match needs at least one arm');
    }
    return MatchExpr(_spanFrom(start), scrutinees, arms);
  }
}
