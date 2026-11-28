// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

/// Measures the Euclid example (example/lean_to_prooflang/euclid/) and pins
/// the numbers in COMPARISON.md, so the write-up can never drift from the
/// code it describes. Regenerate the table with UPDATE_GOLDENS=1.
///
/// The same rules are applied to both languages:
/// - a *code line* is a non-blank line that is not only a comment;
/// - *tokens* are identifiers/numbers (letters, digits, `_`, `'`, `.`,
///   subscripts) or single symbols, counted on code, comments excluded;
/// - each code line belongs to a definition, a theorem statement, or a
///   proof (anything else — `namespace`, `module` — is "other").
void main() {
  const dir = 'example/lean_to_prooflang/euclid';
  final update = Platform.environment['UPDATE_GOLDENS'] == '1';

  test('COMPARISON.md contains the measured table', () {
    final lean = measureLean(File('$dir/Baseline.lean').readAsStringSync());
    final pl = measureProofLang(
      File('$dir/Euclid.prooflang').readAsStringSync(),
      excludeDeclarations: {'NatPrime', 'prime_iff', 'euclid_mathlib'},
    );
    final table = renderTable(lean, pl);
    final doc = File('$dir/COMPARISON.md');
    final text = doc.readAsStringSync();
    const begin = '<!-- metrics:begin -->\n';
    const end = '<!-- metrics:end -->';
    final i = text.indexOf(begin), j = text.indexOf(end);
    expect(i, isNonNegative, reason: 'COMPARISON.md lacks the metrics markers');
    final current = text.substring(i + begin.length, j);
    if (update) {
      doc.writeAsStringSync(text.replaceRange(i + begin.length, j, table));
      return;
    }
    expect(current, table);
  });

  test('the optimized theorem is the imported Mathlib theorem (same hash)', () {
    final c = Compilation.run(
      MemorySourceProvider({
        '$dir/Euclid.prooflang': File('$dir/Euclid.prooflang')
            .readAsStringSync(),
        '$dir/Imported.prooflang': File('$dir/Imported.prooflang')
            .readAsStringSync(),
      }),
      root: dir,
      config: null,
      entryPaths: ['$dir/Euclid.prooflang', '$dir/Imported.prooflang'],
    );
    expect(c.hasErrors, isFalse);
    String hashOf(String module, String name) => c.elaboration.modules
        .singleWhere((m) => m.name == module)
        .hashes[ConstRef(module, name)]!;
    final optimized = hashOf('Euclid', 'euclid_mathlib');
    expect(optimized, hashOf('Imported', 'exists_infinite_primes'));
    // The value COMPARISON.md quotes.
    expect(optimized, startsWith('pl1:cc609a9a'));
    expect(optimized, endsWith('dc0f'));
    expect(
      File('$dir/COMPARISON.md').readAsStringSync(),
      contains('`pl1:cc609a9a…dc0f`'),
    );
  });
}

/// Per-category code lines and tokens.
final class Metrics {
  final Map<String, int> lines = {};
  final Map<String, int> tokens = {};

  void add(String category, String code) {
    lines[category] = (lines[category] ?? 0) + 1;
    tokens[category] = (tokens[category] ?? 0) + countTokens(code);
  }

  int get totalLines => lines.values.fold(0, (a, b) => a + b);

  int get totalTokens => tokens.values.fold(0, (a, b) => a + b);
}

final _token = RegExp(r"[\p{L}\p{N}_'.!?₀-₉]+|[^\s\p{L}\p{N}]", unicode: true);

int countTokens(String code) => _token.allMatches(code).length;

/// Lean: line-based. `/- … -/` blocks and `--` comments are removed; a
/// top-level `def` starts a definition; a `theorem` is a statement up to the
/// line holding `:=`, and a proof after it.
Metrics measureLean(String text) {
  final m = Metrics();
  var inBlockComment = false;
  String? decl; // 'definition' | 'statement' | 'proof'
  for (final raw in text.split('\n')) {
    var line = raw;
    if (inBlockComment) {
      final close = line.indexOf('-/');
      if (close < 0) continue;
      line = line.substring(close + 2);
      inBlockComment = false;
    }
    final open = line.indexOf('/-');
    if (open >= 0) {
      final close = line.indexOf('-/', open + 2);
      if (close < 0) {
        inBlockComment = true;
        line = line.substring(0, open);
      } else {
        line = line.substring(0, open) + line.substring(close + 2);
      }
    }
    final comment = line.indexOf('--');
    if (comment >= 0) line = line.substring(0, comment);
    final code = line.trim();
    if (code.isEmpty) continue;

    if (!line.startsWith(' ')) {
      if (code.startsWith('def ')) {
        decl = 'definition';
      } else if (code.startsWith('theorem ')) {
        decl = 'statement';
      } else {
        decl = null;
        m.add('other', code);
        continue;
      }
    }
    m.add(decl ?? 'other', code);
    if (decl == 'statement' && code.contains(':=')) decl = 'proof';
  }
  return m;
}

/// ProofLang: by declaration, from the parser's spans. Declarations named
/// in [excludeDeclarations] (and their proofs) are left out — for the
/// Mathlib bridge, which the Lean baseline has no counterpart for.
Metrics measureProofLang(
  String text, {
  Set<String> excludeDeclarations = const {},
}) {
  final file = SourceFile('Euclid.prooflang', text);
  final r = parse(file);
  final category = <int, String?>{}; // line → category
  for (final d in r.module.declarations) {
    final c = excludeDeclarations.contains(d.name.name)
        ? null
        : switch (d) {
            ProofDecl() => 'proof',
            TheoremDecl() => 'statement',
            _ => 'definition',
          };
    final first = file.lineOf(d.span.start);
    final last = file.lineOf(d.span.end);
    for (var l = first; l <= last; l++) {
      category[l] = c ?? '_excluded';
    }
  }
  final m = Metrics();
  for (var l = 1; l <= file.lineCount; l++) {
    var line = file.lineText(l);
    final comment = line.indexOf('--');
    if (comment >= 0) line = line.substring(0, comment);
    final code = line.trim();
    if (code.isEmpty) continue;
    final c = category[l] ?? 'other';
    if (c == '_excluded') continue;
    m.add(c, code);
  }
  return m;
}

String renderTable(Metrics lean, Metrics pl) {
  String row(String label, String category) {
    String cell(Metrics m) =>
        '${m.lines[category] ?? 0} lines, ${m.tokens[category] ?? 0} tokens';
    return '| $label | ${cell(lean)} | ${cell(pl)} |';
  }

  return [
    '| | Lean 4 (`Baseline.lean`) | ProofLang (`Euclid.prooflang`) |',
    '|---|---|---|',
    row('Definitions', 'definition'),
    row('Theorem statements', 'statement'),
    row('Proofs', 'proof'),
    row('Other (namespaces, module)', 'other'),
    '| **Total** | **${lean.totalLines} lines, ${lean.totalTokens} tokens** '
        '| **${pl.totalLines} lines, ${pl.totalTokens} tokens** |',
    '',
  ].join('\n');
}
