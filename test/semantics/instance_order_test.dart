// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// When a stated instance (`f{i}(…)`) is elaborated (since 0.92.0): as
/// Lean synthesizes an instance once its class's inputs are known, not in
/// place. The order decides which side fixes an implicit argument both
/// determine, the instance's type or an argument's, and so whether the
/// solution is a type synonym (`Wrap(ℕ)`, as Lean has it) or its
/// unfolding (`ℕ`): a different term, and hash.
void main() {
  const declarations = '''
extern Wrap(α: Type) → Type = Wrap unfolds to α

extern class C(α: Type) → Type = C

extern useC({α: Type}, i: C(α), f: α → α) → Prop = useC

extern class D(F: Type, α: Type) → Type = D

extern coe({F: Type}, {α: Type}, i: D(F, α), e: F, x: α) → ℕ = coe
''';

  /// Theorem `t`'s statement as the IR printer writes it.
  String statementOf(String theorem) {
    final c = compileOne('$declarations\n$theorem');
    // Errors only: a test shadows a name on purpose (PL2014, a warning).
    expect(c.hasErrors, isFalse, reason: '${c.diagnostics}');
    final t = declNamed(c, 'M', 't') as IrTheorem;
    return const IrPrinter().term(t.statement);
  }

  test('an instance whose input is open waits for the arguments', () {
    // `C(?α)`: `f` fixes `α` as `Wrap(ℕ)`, not the instance's `ℕ`.
    expect(
      statementOf('theorem t(x: C(ℕ), f: Wrap(ℕ) → Wrap(ℕ)): useC{x}(f)\n'),
      contains('useC(Wrap(ℕ)'),
    );
  });

  test('an instance whose input is known comes before the next argument', () {
    // `D(?F, ?α)` is ready once `e` fixes `F`: the instance then fixes `α`
    // as `Wrap(ℕ)`, before `x` (`ℕ`) is elaborated.
    expect(
      statementOf(
        'theorem t(i: D(ℕ, Wrap(ℕ)), e ∈ ℕ, x ∈ ℕ): coe{i}(e, x) = 0\n',
      ),
      contains('coe(ℕ, Wrap(ℕ)'),
    );
  });

  test("an inner call never gives an outer call's instance", () {
    // `x` is the instance, and also the λ's own binder: the instance must
    // be read in the call's scope, not under the λ (where `idN(x)` is a
    // call of its own).
    expect(
      statementOf(
        'extern idN(n ∈ ℕ) → ℕ = idN\n\n'
        'theorem t(x: C(ℕ)): useC{x}(λ x: ℕ ↦ idN(x))\n',
      ),
      contains('useC(ℕ'),
    );
  });

  test('a wrong instance is still a type mismatch', () {
    final c = compileOne(
      '$declarations\n'
      'theorem t(x: C(ℤ), f: ℕ → ℕ): useC{x}(f)\n',
    );
    expect(errorCodes(c), contains('PL3001'));
  });
}
