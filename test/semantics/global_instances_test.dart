// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// Since 0.83.0 `∈` finds Lean's global `Membership` instances (`Option`,
/// `List`, `Array`), and `\` is read at any type with an `SDiff` instance:
/// one in scope, or Lean's pointwise one at a function type.
void main() {
  group('∈ at a Lean collection', () {
    const option = 'extern Option(α: Type) → Type = Option from Init.Prelude\n';

    test('b ∈ o at Option', () {
      expectClean(
        compileOne('''
${option}theorem t(α: Type, o: Option(α), b: α, h: b ∈ o): b ∈ o
'''),
      );
    });

    test('a bounded quantifier over an Option', () {
      expectClean(
        compileOne('''
${option}theorem t(α: Type, o: Option(α)): ∀ b ∈ o: b = b
'''),
      );
    });

    test('a ∈ l at the prelude List', () {
      expectClean(
        compileOne('theorem t(α: Type, l: List(α), a: α, h: a ∈ l): a ∈ l\n'),
      );
    });

    test('the element side is checked against the element type', () {
      final c = compileOne('''
${option}theorem t(α: Type, o: Option(α), n: ℕ): n ∈ o
''');
      expect(errorCodes(c), isNotEmpty);
    });

    test('∉ at Option, as a bounded binder', () {
      expectClean(
        compileOne('''
${option}theorem t(α: Type, o: Option(α)): ∀ b ∉ o: b = b
'''),
      );
    });

    // Lean has no `Union`, `HasSubset` or `SDiff` instance on these.
    for (final (name, statement) in [
      ('∪', 'o ∪ p = o'),
      ('∩', 'o ∩ p = o'),
      ('⊆', 'o ⊆ p'),
      ('\\', 'o \\ p = o'),
    ]) {
      test('$name at Option is still refused', () {
        final c = compileOne('''
${option}theorem t(α: Type, o: Option(α), p: Option(α)): $statement
''');
        expect(errorCodes(c), contains('PL3010'));
      });
    }

    test('an extern of another Lean name is no collection', () {
      final c = compileOne('''
extern Box(α: Type) → Type = X.Box from X
theorem t(α: Type, o: Box(α), b: α): b ∈ o
''');
      expect(errorCodes(c), contains('PL3010'));
    });
  });

  group('\\ at an SDiff instance', () {
    const sdiff = 'extern class SDiff(α: Type) → Type = SDiff from Init.Core\n';

    test('pointwise, at a function type, with a family of instances', () {
      expectClean(
        compileOne('''
${sdiff}theorem t(ι: Type, π: ι → Type, inst: (i: ι) → SDiff(π(i)), x: (i: ι) → π(i), y: (i: ι) → π(i)): x \\ y = (λ i: ι ↦ x(i) \\ y(i))
'''),
      );
    });

    test('a pointwise difference applies', () {
      expectClean(
        compileOne('''
${sdiff}theorem t(ι: Type, π: ι → Type, inst: (i: ι) → SDiff(π(i)), x: (i: ι) → π(i), y: (i: ι) → π(i), i: ι): (x \\ y)(i) = x(i) \\ y(i)
'''),
      );
    });

    test('at a type with an instance in scope', () {
      expectClean(
        compileOne('''
${sdiff}theorem t(α: Type, inst: SDiff(α), a: α, b: α): a \\ b = a \\ b
'''),
      );
    });

    test('a type with no instance is still refused', () {
      final c = compileOne('''
${sdiff}theorem t(ι: Type, β: Type, x: ι → β, y: ι → β): x \\ y = x
''');
      expect(errorCodes(c), contains('PL3010'));
    });

    test('an instance at one fibre is no pointwise instance', () {
      // `Pi.instSDiff` needs `∀ i, SDiff (π i)`; `SDiff (π c)` is not it.
      final c = compileOne('''
${sdiff}theorem t(ι: Type, π: ι → Type, c: ι, inst: SDiff(π(c)), x: (i: ι) → π(i), y: (i: ι) → π(i)): x \\ y = x
''');
      expect(errorCodes(c), contains('PL3010'));
    });

    test('pointwise at a codomain of sets', () {
      expectClean(
        compileOne(
          'theorem t(ι: Type, α: Type, x: ι → Set(α), y: ι → Set(α), i: ι): '
          '(x \\ y)(i) ⊆ x(i)\n',
        ),
      );
    });

    test('a set difference is unchanged', () {
      expectClean(
        compileOne('theorem t(α: Type, s: Set(α), u: Set(α)): s \\ u ⊆ s\n'),
      );
    });
  });
}
