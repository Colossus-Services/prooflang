// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

LexResult _lex(String text) => lex(SourceFile('t', text));

List<TokenKind> _kinds(String text) =>
    _lex(text).tokens.map((t) => t.kind).toList();

/// Kinds without the trailing NEWLINE/EOF, for single-line operator checks.
List<TokenKind> _lineKinds(String text) =>
    _kinds(text)
        .where((k) => k != TokenKind.newline && k != TokenKind.eof)
        .toList();

void main() {
  group('Unicode operators and ASCII aliases lex to the same kind', () {
    const pairs = <(String, String, TokenKind)>[
      ('∀', 'forall', TokenKind.forall),
      ('∃', 'exists', TokenKind.exists),
      ('∃!', 'exists!', TokenKind.existsUnique),
      ('λ', 'fun', TokenKind.lambda),
      ('∈', 'in', TokenKind.mem),
      ('∉', 'notin', TokenKind.notMem),
      ('⊆', 'subset', TokenKind.subset),
      ('∧', 'and', TokenKind.and),
      ('∨', 'or', TokenKind.or),
      ('¬', 'not', TokenKind.not),
      ('→', '->', TokenKind.implies),
      ('→', 'implies', TokenKind.implies),
      ('↔', '<->', TokenKind.iff),
      ('↔', 'iff', TokenKind.iff),
      ('≠', '!=', TokenKind.neq),
      ('≤', '<=', TokenKind.le),
      ('≥', '>=', TokenKind.ge),
      ('∪', 'union', TokenKind.union),
      ('∩', 'inter', TokenKind.inter),
      ('×', 'times', TokenKind.product),
      ('∘', 'compose', TokenKind.compose),
      ('∣', 'divides', TokenKind.divides),
      ('↦', '=>', TokenKind.mapsTo),
    ];
    for (final (unicode, ascii, kind) in pairs) {
      test('$unicode / $ascii', () {
        expect(_lineKinds(unicode), [kind]);
        expect(_lineKinds(ascii), [kind]);
      });
    }

    test('ASCII-only operators', () {
      expect(_lineKinds(r'= < > + - * / % ^ \ :='), [
        TokenKind.eq,
        TokenKind.lt,
        TokenKind.gt,
        TokenKind.plus,
        TokenKind.minus,
        TokenKind.star,
        TokenKind.slash,
        TokenKind.percent,
        TokenKind.caret,
        TokenKind.setMinus,
        TokenKind.assign,
      ]);
    });
  });

  group('identifiers and keywords', () {
    test('Unicode letters, number sets, subscripts and primes', () {
      final tokens = _lex("ℝ ℕ α x₁ f' _tmp 𝔽").tokens;
      final idents = tokens.where((t) => t.kind == TokenKind.identifier);
      expect(idents.map((t) => t.lexeme), [
        'ℝ',
        'ℕ',
        'α',
        'x₁',
        "f'",
        '_tmp',
        '𝔽',
      ]);
    });

    test('λ is never part of an identifier', () {
      expect(_lineKinds('λx'), [TokenKind.lambda, TokenKind.identifier]);
    });

    test('soft keywords are identifiers', () {
      expect(
        _lineKinds('given prove strategy laws extends'),
        List.filled(5, TokenKind.identifier),
      );
    });

    test('hard keywords', () {
      expect(_lineKinds('theorem proof definition'), [
        TokenKind.kwTheorem,
        TokenKind.kwProof,
        TokenKind.kwDefinition,
      ]);
    });
  });

  group('literals', () {
    test('naturals have arbitrary precision', () {
      final t = _lex('123456789012345678901234567890').tokens.first;
      expect(t.kind, TokenKind.nat);
      expect(t.value, BigInt.parse('123456789012345678901234567890'));
    });

    test('decimals keep their text; `x.1` is field access', () {
      expect(_lex('3.14').tokens.first.value, '3.14');
      expect(_lineKinds('p.1'), [
        TokenKind.identifier,
        TokenKind.dot,
        TokenKind.nat,
      ]);
    });

    test('`p.1.2` is two projections, not `p . 1.2`', () {
      expect(_lineKinds('p.1.2'), [
        TokenKind.identifier,
        TokenKind.dot,
        TokenKind.nat,
        TokenKind.dot,
        TokenKind.nat,
      ]);
      // A number not right after a `.` is still a decimal.
      expect(_lineKinds('x + 1.2'), [
        TokenKind.identifier,
        TokenKind.plus,
        TokenKind.decimal,
      ]);
      expect(_lineKinds('p . 1.2').last, TokenKind.decimal);
    });

    test('durations', () {
      final t = _lex('30s 500ms 2m 1h').tokens;
      expect(t.take(4).map((t) => t.kind), List.filled(4, TokenKind.duration));
      expect(t[1].value, (BigInt.from(500), DurationUnit.ms));
      // `3sec` is not a duration: a nat followed by an identifier.
      expect(_lineKinds('3sec'), [TokenKind.nat, TokenKind.identifier]);
    });

    test('strings and escapes', () {
      expect(_lex(r'"a\"b\\c\n"').tokens.first.value, 'a"b\\c\n');
    });

    test('unterminated string and invalid escape are reported', () {
      expect(
        _lex('"abc').diagnostics.single.code,
        ParseCodes.unterminatedString,
      );
      expect(_lex(r'"a\q"').diagnostics.single.code, ParseCodes.invalidEscape);
    });
  });

  group('comments', () {
    test('line and nested block comments are skipped', () {
      expect(_lineKinds('a -- comment\n'), [TokenKind.identifier]);
      expect(_lineKinds('a /- x /- nested -/ y -/ b'), [
        TokenKind.identifier,
        TokenKind.identifier,
      ]);
    });

    test('unterminated block comment', () {
      expect(
        _lex('a /- x').diagnostics.single.code,
        ParseCodes.unterminatedComment,
      );
    });
  });

  group('layout', () {
    test('INDENT / DEDENT / NEWLINE', () {
      expect(_kinds('a:\n    b\n    c\nd\n'), [
        TokenKind.identifier, TokenKind.colon, TokenKind.newline, //
        TokenKind.indent, TokenKind.identifier, TokenKind.newline,
        TokenKind.identifier, TokenKind.newline,
        TokenKind.dedent, TokenKind.identifier, TokenKind.newline,
        TokenKind.eof,
      ]);
    });

    test('blank and comment-only lines do not affect layout', () {
      expect(_kinds('a:\n\n    -- note\n    b\n'), [
        TokenKind.identifier, TokenKind.colon, TokenKind.newline, //
        TokenKind.indent, TokenKind.identifier, TokenKind.newline,
        TokenKind.dedent, TokenKind.eof,
      ]);
    });

    test('line breaks inside brackets are ignored', () {
      expect(_kinds('f(a,\n      b)\n'), [
        TokenKind.identifier, TokenKind.lParen, TokenKind.identifier, //
        TokenKind.comma, TokenKind.identifier, TokenKind.rParen,
        TokenKind.newline, TokenKind.eof,
      ]);
    });

    test('a trailing binary operator continues the line', () {
      expect(_kinds('a ∧\n    b\n'), [
        TokenKind.identifier, TokenKind.and, TokenKind.identifier, //
        TokenKind.newline, TokenKind.eof,
      ]);
    });

    test('pending DEDENTs are closed at end of file', () {
      expect(_kinds('a:\n  b:\n    c').reversed.take(4).toList().reversed, [
        TokenKind.newline,
        TokenKind.dedent,
        TokenKind.dedent,
        TokenKind.eof,
      ]);
    });

    test('tab in indentation is an error', () {
      expect(
        _lex('a:\n\tb\n').diagnostics.single.code,
        ParseCodes.tabIndentation,
      );
    });

    test('dedent to an unknown level is an error', () {
      expect(
        _lex('a:\n    b\n  c\n').diagnostics.single.code,
        ParseCodes.inconsistentDedent,
      );
    });

    test('an unclosed bracket is reported at the next declaration', () {
      final r = _lex('theorem a: f(x\ntheorem b: y\n');
      expect(r.diagnostics.single.code, ParseCodes.unclosedBracket);
      expect(r.diagnostics.single.span.text, '(');
      // The second theorem still starts a fresh logical line.
      final kinds = r.tokens.map((t) => t.kind).toList();
      final second = kinds.lastIndexOf(TokenKind.kwTheorem);
      expect(kinds[second - 1], TokenKind.newline);
    });
  });

  group('raw tactic blocks', () {
    test('inline form', () {
      final t = _lex('proof p: by: exact foo -- keep\n').tokens;
      final raw = t.firstWhere((t) => t.kind == TokenKind.rawTactic);
      expect(raw.value, 'exact foo -- keep');
      expect(raw.span.text, 'exact foo -- keep');
    });

    test('block form keeps relative indentation and inner blank lines', () {
      const src =
          'proof p:\n'
          '    by:\n'
          '        induction n with\n'
          '        | zero => rfl\n'
          '\n'
          '        | succ k ih =>\n'
          '          simp\n'
          'theorem next: P\n';
      final r = _lex(src);
      expect(r.diagnostics, isEmpty);
      final raw = r.tokens.firstWhere((t) => t.kind == TokenKind.rawTactic);
      expect(
        raw.value,
        'induction n with\n| zero => rfl\n\n| succ k ih =>\n  simp',
      );
      // No INDENT is produced for the raw block itself; the following
      // declaration is back at the top level.
      final kinds = r.tokens.map((t) => t.kind).toList();
      final rawIndex = kinds.indexOf(TokenKind.rawTactic);
      expect(kinds.sublist(rawIndex, rawIndex + 4), [
        TokenKind.rawTactic,
        TokenKind.newline,
        TokenKind.dedent,
        TokenKind.kwTheorem,
      ]);
    });

    test('ProofLang keywords inside a tactic block are not lexed', () {
      final r = _lex('proof p:\n    by:\n        theorem := λ\n');
      expect(r.diagnostics, isEmpty);
      expect(r.tokens.where((t) => t.kind == TokenKind.kwTheorem).length, 0);
    });

    test('empty block is reported', () {
      expect(
        _lex('proof p:\n    by:\ntheorem t: P\n').diagnostics.single.code,
        ParseCodes.emptyTacticBlock,
      );
    });
  });

  test('unexpected character', () {
    // (`!` is a token since 0.5.0: postfix factorial; `@` since 0.152.0.)
    final r = _lex('a # b');
    expect(r.diagnostics.single.code, ParseCodes.unexpectedCharacter);
    expect(r.diagnostics.single.span.startLocation.column, 3);
  });
}
