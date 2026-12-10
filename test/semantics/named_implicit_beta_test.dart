// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:test/test.dart';

import 'support.dart';

/// A named implicit is β-reduced where its parameter is applied (since
/// 0.104.0), as an explicit argument is (0.97.0): `π := λ x ↦ ℕ` in a later
/// type's `π(j)` reads `ℕ`, as Lean's `instantiateForall` gives it
/// (`OrderHom.apply`'s `Pi.evalOrderHom (π := fun _ => β)`, whose type an
/// enclosing call's implicit is solved from).
void main() {
  const externs = '''
extern Eval({ι: Type}, {π: (i: ι) → Type}, i: ι) → ((j: ι) → π(j)) = Foo.eval

extern Same({α: Type}, a: α) → α = Foo.same
''';

  test('the type a call is read at is reduced', () {
    // `Same`'s `α` is solved from `Eval`'s type: with the redex kept, it
    // would be `(j: ℕ) → (λ x ↦ ℕ)(j)` and hash apart from `(j: ℕ) → ℕ`.
    final solved = hashOf(
      '${externs}theorem t: Same(Eval{ι := ℕ, π := (λ x: ℕ ↦ ℕ)}(0)) = '
          'Eval{ι := ℕ, π := (λ x: ℕ ↦ ℕ)}(0)\n',
      't',
    );
    final stated = hashOf(
      '${externs}theorem t: Same{α := (j: ℕ) → ℕ}(Eval{ι := ℕ, π := '
          '(λ x: ℕ ↦ ℕ)}(0)) = Eval{ι := ℕ, π := (λ x: ℕ ↦ ℕ)}(0)\n',
      't',
    );
    expect(solved, stated);
  });
}
