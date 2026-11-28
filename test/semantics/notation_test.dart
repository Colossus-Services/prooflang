// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Textbook notation: `a ≡ b (mod n)` and `n!`.
void main() {
  test('round-trip through the canonical printer', () {
    for (final src in [
      'theorem t(a, b, n ∈ ℕ): a ≡ b (mod n) → b ≡ a (mod n)\n',
      'theorem t(n ∈ ℕ): n! > 0\n',
      'theorem t(n ∈ ℕ): (n + 1)! = (n + 1) * n!\n',
      'theorem t(a, n ∈ ℕ): a ^ 2 ≡ 1 (mod n + 1) ∧ a! ≥ 1\n',
    ]) {
      final r = parseString(src);
      expect(r.diagnostics, isEmpty, reason: src);
      final printed = const AstPrinter().printModule(r.module);
      expect(printed, src);
      expect(parseString(printed).module, r.module);
    }
  });

  test('`≡ (mod n)` means ModEq(n, a, b); `===` is its ASCII spelling', () {
    final call = hashOf('theorem t(a, b, n ∈ ℕ): ModEq(n, a, b)', 't');
    expect(hashOf('theorem t(a, b, n ∈ ℕ): a ≡ b (mod n)', 't'), call);
    expect(hashOf('theorem t(a, b, n ∈ ℕ): a === b (mod n)', 't'), call);
  });

  test('`n!` means factorial(n)', () {
    expect(
      hashOf('theorem t(n ∈ ℕ): n! > 0', 't'),
      hashOf('theorem t(n ∈ ℕ): factorial(n) > 0', 't'),
    );
  });

  test('`!=` is still ≠, `n! = m` is factorial', () {
    expect(
      hashOf('theorem t(n, m ∈ ℕ): n != m', 't'),
      hashOf('theorem t(n, m ∈ ℕ): n ≠ m', 't'),
    );
    expect(
      hashOf('theorem t(n, m ∈ ℕ): n! = m', 't'),
      hashOf('theorem t(n, m ∈ ℕ): factorial(n) = m', 't'),
    );
  });

  test('notation is the prelude constant even when a module shadows it', () {
    final c = compileOne(
      'definition ModEq(n ∈ ℕ, a ∈ ℕ, b ∈ ℕ) → Prop: a % n = b % n\n'
      'theorem t(a, n ∈ ℕ): a ≡ a (mod n)\n',
    );
    expectClean(c);
    final t = declNamed(c, 'M', 't') as IrTheorem;
    final (head, _) = appSpine(t.statement);
    expect((head as IrConst).ref, const ConstRef.std('ModEq'));
  });

  test('a congruence without `(mod n)` is a parse error with a hint', () {
    final r = parseString('theorem t(a, b ∈ ℕ): a ≡ b\n');
    expect(r.diagnostics.single.hints.single, contains('(mod n)'));
  });

  test('a call is still a call: `f (x)` is not mistaken for a modulus', () {
    expect(
      parseString('theorem t(f: ℕ → ℕ): f (1) = f(1)\n').diagnostics,
      isEmpty,
    );
  });

  test('the generated Lean uses Nat.ModEq and Nat.factorial', () {
    final c = compileOne('theorem t(a, n ∈ ℕ): a! ≡ a! (mod n)\n');
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(lean, contains('Nat.ModEq n (Nat.factorial a) (Nat.factorial a)'));
  });
}
