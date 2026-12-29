// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

/// `parse(print(parse(x))) == parse(x)`: the canonical printer loses nothing
/// the AST records, and the parser reads canonical output back unchanged.
void main() {
  const printer = AstPrinter();

  void expectRoundTrip(String uri, String source) {
    final first = parseString(source, uri: uri);
    expect(first.diagnostics, isEmpty, reason: 'source must parse cleanly');
    final printed = printer.printModule(first.module);
    final second = parseString(printed, uri: '$uri (printed)');
    expect(
      second.diagnostics,
      isEmpty,
      reason:
          'printed form must parse:\n$printed\n'
          '${const TextDiagnosticRenderer().renderAll(second.diagnostics)}',
    );
    expect(
      dumpAst(second.module, includeSpans: false),
      dumpAst(first.module, includeSpans: false),
      reason: 'printed form:\n$printed',
    );
    expect(second.module, first.module);
    // Printing is idempotent: canonical text is a fixed point.
    expect(printer.printModule(second.module), printed);
  }

  test('an ascription of a name before → keeps its side (0.71.0)', () {
    // Printed bare, `s ⊆ (e: Set(ℕ)) → s = e` reads back with `(e:
    // Set(ℕ)) → …` a Π binder.
    for (final source in [
      'theorem t(s: Set(ℕ), e: Set(ℕ)): (s ⊆ (e: Set(ℕ))) → s = e\n',
      'theorem t(e: Set(ℕ)): ((e: Set(ℕ)) = e) → e = e\n',
    ]) {
      expectRoundTrip('ascription', source);
    }
  });

  test('universe levels, declared and stated (0.142.0)', () {
    expectRoundTrip(
      'levels',
      'extern Small.{w, v}(α: Type(v)) → Prop = Small\n'
          'extern Card.{u} → Type(u + 1) = Cardinal\n'
          'theorem t(α: Type(v), c: Card.{u + 1}): '
          'Small.{max(w, v), v}(α) ∧ c = c\n',
    );
  });

  test('a variable with none of its arguments filled in (0.152.0)', () {
    expectRoundTrip(
      'all arguments',
      'theorem t(P: {n: ℕ} → {m: ℕ} → Prop, h: R(@P)): '
          '@P(1, 2) ∧ R(@P) ∧ @P(1, 2) = P\n',
    );
  });

  final corpora = [
    Directory('example/benchmark'),
    Directory('example/automation'),
    Directory('example/prooflang_project'),
    Directory('test/golden/valid'),
  ];
  for (final dir in corpora) {
    group('round-trip ${dir.path}', () {
      final files =
          dir
              .listSync(recursive: true)
              .whereType<File>()
              .where((f) => f.path.endsWith('.prooflang'))
              .toList()
            ..sort((a, b) => a.path.compareTo(b.path));
      for (final f in files) {
        test(f.path, () => expectRoundTrip(f.path, f.readAsStringSync()));
      }
    });
  }

  group('round-trip expressions needing parentheses', () {
    // Each source is written so that dropping a parenthesis would change the
    // parse; the printer must reinsert exactly what is needed.
    const sources = [
      'theorem t: (a + b) * c = a * b + c',
      'theorem t: a - (b - c) = a - b - c',
      'theorem t: (a ^ b) ^ c = a ^ b ^ c',
      'theorem t: (P → Q) → R',
      'theorem t: ¬(P ∧ Q) ↔ ¬P ∨ ¬Q',
      'theorem t: (∀ x ∈ S: P(x)) ∧ Q',
      'theorem t: P ∧ ∀ x ∈ S: Q(x) ∨ R',
      'theorem t: f((∀ x: P(x)), y) = z',
      'theorem t: -(-a) = a',
      'theorem t: -a ^ 2 = -(a ^ 2)',
      'theorem t: (f ∘ g)(x) = f(g(x))',
      'theorem t: (a = b) = c',
      'theorem t: |a - |b|| ≤ |a| + |b|',
      'definition F: {x ∈ A ∪ B | x ∉ C}',
      'definition F: (x: ℕ) → Fin(x) × ℕ',
      'definition F: (λ x ↦ x + 1)(2)',
      'definition F: (if c then a else b) + 1',
      'theorem t: (x : ℝ) > 0',
    ];
    for (final s in sources) {
      test(s, () => expectRoundTrip('<inline>', '$s\n'));
    }
  });
}
