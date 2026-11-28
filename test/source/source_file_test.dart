// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

void main() {
  group('SourceFile', () {
    test('lines and 1-based locations', () {
      final f = SourceFile('t', 'ab\ncde\n\nf');
      expect(f.lineCount, 4);
      expect(f.lineText(2), 'cde');
      expect(f.lineText(3), '');
      expect(f.locationOf(0).toString(), '1:1');
      expect(f.locationOf(4).toString(), '2:2');
      expect(f.locationOf(8).toString(), '4:1');
      expect(f.locationOf(f.text.length).toString(), '4:2');
    });

    test('CRLF and lone CR both end a line', () {
      final f = SourceFile('t', 'a\r\nb\rc');
      expect(f.lineCount, 3);
      expect(f.lineText(1), 'a');
      expect(f.lineText(2), 'b');
      expect(f.locationOf(5).toString(), '3:1');
    });

    test('columns count code points, not UTF-16 units', () {
      // 𝔽 is a surrogate pair (2 code units) but one column.
      final f = SourceFile('t', 'x ∈ 𝔽 → ℝ');
      final arrow = f.text.indexOf('→');
      expect(arrow, 7); // x,space,∈,space,𝔽(2),space
      expect(f.locationOf(arrow).column, 7);
      expect(f.locationOf(f.text.indexOf('ℝ')).column, 9);
    });

    test('span text, union and JSON', () {
      final f = SourceFile('m.prooflang', 'theorem foo: P');
      final a = f.span(0, 7);
      final b = f.span(8, 11);
      expect(a.text, 'theorem');
      expect(a.union(b).text, 'theorem foo');
      expect(b.toJson(), {
        'file': 'm.prooflang',
        'start': {'offset': 8, 'line': 1, 'column': 9},
        'end': {'offset': 11, 'line': 1, 'column': 12},
      });
    });

    test('invalid spans are rejected', () {
      final f = SourceFile('t', 'abc');
      expect(() => f.span(2, 1), throwsRangeError);
      expect(() => f.span(0, 4), throwsRangeError);
    });
  });

  group('TextDiagnosticRenderer', () {
    test('renders code, location, caret, hint and phase', () {
      final f = SourceFile('Main.prooflang', 'theorem t:\n    a ∈ ℝ ≤ b\n');
      final start = f.text.indexOf('≤');
      final d = Diagnostic(
        ParseCodes.chainedRelation,
        f.span(start, start + 1),
        'relations cannot be chained',
        hints: ['write a conjunction'],
      );
      expect(const TextDiagnosticRenderer().render(d), '''
error[PL1101]: relations cannot be chained
 --> Main.prooflang:2:11
  |
2 |     a ∈ ℝ ≤ b
  |           ^
  = hint: write a conjunction
  = phase: parse
''');
    });

    test('JSON rendering is versioned and positioned', () {
      final f = SourceFile('m', 'x');
      final d = Diagnostic(ParseCodes.unexpectedCharacter, f.span(0, 1), 'bad');
      final json = const JsonDiagnosticRenderer().toJson([d]);
      expect(json['version'], 1);
      final first = (json['diagnostics'] as List).single as Map;
      expect(first['code'], 'PL1001');
      expect(first['phase'], 'parse');
      expect(first['severity'], 'error');
      expect((first['start'] as Map)['column'], 1);
    });
  });
}
