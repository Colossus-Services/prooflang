// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Implicit parameters `{α: Type}` and auto-bound Greek type variables.
void main() {
  test('round-trip through the canonical printer', () {
    for (final src in [
      'definition twice({α: Type}, f: α → α, x ∈ α) → α: f(f(x))\n',
      'definition pair({α, β: Type}, a ∈ α, b ∈ β) → α × β: (a, b)\n',
    ]) {
      final r = parseString(src);
      expect(r.diagnostics, isEmpty, reason: src);
      final printed = const AstPrinter().printModule(r.module);
      expect(printed, src);
      expect(parseString(printed).module, r.module);
    }
  });

  test('an implicit parameter is an implicit binder', () {
    final c = compileOne(
      'definition twice({α: Type}, f: α → α, x ∈ α) → α: f(f(x))\n',
    );
    expectClean(c);
    final d = declNamed(c, 'M', 'twice') as IrDefinition;
    expect(d.params.first.binder.info, BinderInfo.implicit);
    expect(d.params.skip(1).map((e) => e.binder.info), [
      BinderInfo.explicit,
      BinderInfo.explicit,
    ]);
  });

  test('callers never pass implicit arguments; they are inferred', () {
    final c = compileOne(
      'definition twice({α: Type}, f: α → α, x ∈ α) → α: f(f(x))\n'
      'theorem t(x ∈ ℕ): twice(λ n ↦ n + 1, x) = x + 2\n',
    );
    expectClean(c);
  });

  test('passing an implicit argument explicitly is an error', () {
    final c = compileOne(
      'definition twice({α: Type}, f: α → α, x ∈ α) → α: f(f(x))\n'
      'theorem t(x ∈ ℕ): twice(ℕ, λ n ↦ n, x) = x\n',
    );
    expect(c.hasErrors, isTrue);
  });

  group('auto-bound type variables', () {
    test('an unbound Greek letter becomes an implicit {α: Type}', () {
      final c = compileOne('definition idf(x ∈ α) → α: x\n');
      expectClean(c);
      final d = declNamed(c, 'M', 'idf') as IrDefinition;
      expect(d.params.first.binder.name, 'α');
      expect(d.params.first.binder.info, BinderInfo.implicit);
      expect(d.params.first.binder.type, IrSort.type);
    });

    test('same meaning as writing the implicit parameter', () {
      expect(
        hashOf('definition c(f: α → α) → (α → α): f', 'c'),
        hashOf('definition c({α: Type}, f: α → α) → (α → α): f', 'c'),
      );
    });

    test('in order of first use, with subscripts and primes', () {
      final c = compileOne('theorem t(f: β₁ → α\', x ∈ β₁): f(x) = f(x)\n');
      expectClean(c);
      final t = declNamed(c, 'M', 't') as IrTheorem;
      expect(t.context.take(2).map((e) => e.binder.name), ['β₁', "α'"]);
    });

    test('a declared Greek parameter is not auto-bound', () {
      final c = compileOne('definition idf(α: Type, x ∈ α) → α: x\n');
      expectClean(c);
      final d = declNamed(c, 'M', 'idf') as IrDefinition;
      expect(d.params.first.binder.info, BinderInfo.explicit);
      expect(d.params, hasLength(2));
    });

    test('a Greek letter bound by a quantifier is not auto-bound', () {
      final c = compileOne('theorem t: ∀ α: Type: ∀ x ∈ α: x = x\n');
      expectClean(c);
      expect((declNamed(c, 'M', 't') as IrTheorem).context, isEmpty);
    });

    test('an unknown ordinary name is still an error', () {
      final c = compileOne('definition idf(x ∈ T) → T: x\n');
      expect(errorCodes(c), contains(SemanticCodes.unknownName.id));
    });

    test('a variable used only in a definition body is not auto-bound', () {
      final c = compileOne('definition k(n ∈ ℕ) → ℕ: (λ x: α ↦ n)(n)\n');
      expect(errorCodes(c), contains(SemanticCodes.unknownName.id));
    });
  });

  test('the generated Lean uses {α : Type}', () {
    final c = compileOne('definition idf(x ∈ α) → α: x\n');
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(lean, contains('def idf {α : Type} (x : α) : α :='));
  });
}
