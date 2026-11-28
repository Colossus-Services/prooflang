// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Regression tests for the findings of the 0.5.0 review (PR #2).
void main() {
  LeanModuleOutput generate(String source) {
    final c = compileOne(source);
    expectClean(c);
    final env = c.environment;
    return LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang');
  }

  group('calc in the codegen', () {
    test('a link proved by search imports the search module', () {
      final out = generate(
        'theorem t(a, b ∈ ℕ, h: a = b): a ≤ b + 0\n'
        'proof t:\n'
        '    calc:\n'
        '        a\n'
        '        = b\n'
        '            strategy search\n'
        '        ≤ b + 0\n',
      );
      expect(out.generatedImports, contains(LeanNames.searchModule));
    });

    test('a constant only in a calculation term gets its import', () {
      // `choose` appears in no statement, only in the chain.
      final out = generate(
        'theorem t(n ∈ ℕ): n ≤ n + 1\n'
        'proof t:\n'
        '    calc:\n'
        '        n\n'
        '        = choose(n, 1)\n'
        '            by: simp\n'
        '        ≤ n + 1\n'
        '            by: simp\n',
      );
      expect(out.text, contains('import Mathlib.Data.Nat.Choose.Basic\n'));
    });

    test('a constant only in a claim gets its import', () {
      final out = generate(
        'theorem t(n ∈ ℕ): n = n\n'
        'proof t:\n'
        '    have c: choose(n, 0) = 1\n'
        '        by: simp\n'
        '    strategy automatic\n',
      );
      expect(out.text, contains('import Mathlib.Data.Nat.Choose.Basic\n'));
    });
  });

  group('`mod` stays an ordinary name outside a congruence', () {
    for (final call in ['gcd(mod, n)', 'gcd(mod + 1, n)', 'f(mod)']) {
      test(call, () {
        final c = compileOne(
          'theorem t(mod, n ∈ ℕ, f: ℕ → ℕ): $call = $call\n',
        );
        expectClean(c);
      });
    }

    test('… including a call inside the congruence\'s right side', () {
      final c = compileOne('theorem t(mod, n ∈ ℕ): 1 ≡ gcd(mod, n) (mod n)\n');
      expectClean(c);
    });

    test('and `(mod n)` still ends the right side', () {
      expectClean(compileOne('theorem t(a, b, n ∈ ℕ): a ≡ b (mod n)\n'));
    });
  });

  group('↔ calculations', () {
    const source =
        'theorem t(a, b ∈ ℕ): a = b ↔ b = a\n'
        'proof t:\n'
        '    calc:\n'
        '        a = b\n'
        '        ↔ b = a\n'
        '            by: exact eq_comm\n';

    test('a link term may be a relation', () {
      final c = compileOne(source);
      expectClean(c);
    });

    test('and prints back as written', () {
      final parsed = parseString(source, uri: 'M.prooflang');
      expect(parsed.diagnostics, isEmpty);
      final printed = const AstPrinter().printModule(parsed.module);
      expect(printed, contains('        ↔ b = a\n'));
      expect(parseString(printed, uri: 'printed').module, parsed.module);
    });
  });

  test('an inductive depends on what its index type mentions', () {
    // `bound` occurs only in V's index type and its constructor's result.
    final c = compileOne(
      'definition bound → ℕ: 3\n'
      'inductive V → (Fin(bound) → Type):\n'
      '    mk → V(0)\n',
    );
    expectClean(c);
    final v = moduleNamed(c, 'M').decls.firstWhere((d) => d.ref.name == 'V');
    final deps = dependenciesOf(v, c.environment).statementDeps;
    expect(deps.map((r) => r.name), contains('bound'));
  });

  test('a self-call instantiates a parameter-dependent result type', () {
    // `f(k)` is a `Fin(k + 1)`, not a `Fin(n + 1)`: the arm is ill-typed,
    // and the checker must say so (before the fix, the self-call kept the
    // outer `n` and the error only surfaced in Lean).
    final c = compileOne(
      'definition f(n ∈ ℕ) → Fin(n + 1):\n'
      '    match n:\n'
      '        0 ↦ 0\n'
      '        k + 1 ↦ f(k)\n',
    );
    expect(errorCodes(c), contains(TypeCodes.typeMismatch.id));
  });
}
