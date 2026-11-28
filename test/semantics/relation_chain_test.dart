// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Relation chains `a < b ≤ c`: relations pointing the same way, meaning
/// the conjunction of the links.
void main() {
  test('round-trip through the canonical printer', () {
    for (final src in [
      'theorem t(x ∈ ℝ): 0 < x < 1 → x > 0\n',
      'theorem t(a, b, c ∈ ℕ): a ≤ b = c\n',
      'theorem t(a, b, c, d ∈ ℕ): a ≥ b > c ≥ d\n',
    ]) {
      final r = parseString(src);
      expect(r.diagnostics, isEmpty, reason: src);
      final printed = const AstPrinter().printModule(r.module);
      expect(printed, src);
      expect(parseString(printed).module, r.module);
    }
  });

  group('same meaning as the conjunction', () {
    final pairs = <String, (String, String)>{
      'two links': (
        'theorem t(x ∈ ℝ): 0 < x < 1',
        'theorem t(x ∈ ℝ): 0 < x ∧ x < 1',
      ),
      'three links, right-nested like ∧': (
        'theorem t(a, b, c, d ∈ ℕ): a ≤ b < c = d',
        'theorem t(a, b, c, d ∈ ℕ): a ≤ b ∧ b < c ∧ c = d',
      ),
      '= fits either direction': (
        'theorem t(a, b, c ∈ ℕ): a = b ≥ c',
        'theorem t(a, b, c ∈ ℕ): a = b ∧ b ≥ c',
      ),
    };
    pairs.forEach((label, pair) {
      test(label, () => expect(hashOf(pair.$1, 't'), hashOf(pair.$2, 't')));
    });
  });

  test('a chain binds tighter than ∧ and →', () {
    expect(
      hashOf('theorem t(x ∈ ℕ): x < 2 < 3 ∧ x = x', 't'),
      hashOf('theorem t(x ∈ ℕ): (x < 2 ∧ 2 < 3) ∧ x = x', 't'),
    );
  });

  group('still an error', () {
    for (final src in [
      'theorem t(a, b, c ∈ ℕ): a < b > c\n', // mixed directions
      'theorem t(a, b, c ∈ ℕ): a ≠ b ≠ c\n', // ≠ does not chain
      'theorem t(a, b ∈ ℕ, S ∈ Set(ℕ)): a < b ∈ S\n', // ∈ does not chain
    ]) {
      test(src.trim(), () {
        final codes = parseString(src).diagnostics.map((d) => d.code);
        expect(codes, contains(ParseCodes.chainedRelation));
      });
    }
  });
}
