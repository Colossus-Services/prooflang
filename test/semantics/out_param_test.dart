// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Output parameters (since 0.95.0): an `extern class` keeps Lean's
/// `outParam` mark on its parameters' types (`α: outParam(Type)`), which
/// reads as its argument everywhere, hashes as its argument, and tells the
/// elaborator when a stated instance is ready: once the class's inputs (its
/// parameters without the mark) are known, as Lean's instance search has
/// it. Before, the class's first argument stood for its inputs.
void main() {
  // A class whose first parameter is its output, as Lean's `Membership`
  // is (`Membership (α : outParam (Type u)) (γ : Type v)`).
  const decls = '''
extern Wrap(α: Type) → Type = Wrap unfolds to α

extern class Mem(α: outParam(Type), γ: Type) → Type = Mem

extern memOf({α: Type}, {γ: Type}, i: Mem(α, γ), s: γ, a: α) → Prop = memOf
''';

  test('a parameter marked an output is a type', () {
    expectClean(compileOne(decls));
  });

  test('an instance is given once its inputs are known, before an output', () {
    // `Mem(?α, ?γ)`: ready once `s` fixes the input `γ`, though the output
    // `α` is open; the instance then fixes `α` as `Wrap(ℕ)`, before `a`
    // (`ℕ`) is elaborated. The first-argument rule waited for `α`.
    final c = compileOne(
      '$decls\n'
      'theorem t(i: Mem(Wrap(ℕ), Set(ℕ)), s: Set(ℕ), a ∈ ℕ): memOf{i}(s, a)\n',
    );
    expect(c.hasErrors, isFalse, reason: '${c.diagnostics}');
    final t = declNamed(c, 'M', 't') as IrTheorem;
    expect(const IrPrinter().term(t.statement), contains('memOf(Wrap(ℕ)'));
  });

  test('the mark is erased by the hash', () {
    String extern(String alpha) =>
        'extern class Mem($alpha, γ: Type) → Type = Mem\n';
    expect(
      hashOf(extern('α: outParam(Type)'), 'Mem'),
      hashOf(extern('α: Type'), 'Mem'),
    );
  });

  test('it reads as its argument', () {
    // `outParam(ℕ)` is `ℕ`: a value of one is a value of the other.
    expectClean(
      compileOne('theorem t(n: outParam(ℕ), g: (m: ℕ) → ℕ): g(n) = 0\n'),
    );
  });
}
