// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/ir/ir_decl.dart';
import 'package:prooflang/src/ir/ir_ops.dart';
import 'package:prooflang/src/ir/ir_printer.dart';
import 'package:prooflang/src/ir/ir_term.dart';
import 'package:prooflang/src/std/prelude.dart';
import 'package:test/test.dart';

import 'support.dart';

/// The statement of theorem `t` in loose module `M`, printed.
String statementOf(String source) {
  final c = compileOne(source);
  expectClean(c);
  final t = declNamed(c, 'M', 't') as IrTheorem;
  return const IrPrinter().sequent(t.context, t.statement);
}

/// The single error of [source]: (code, message).
(String, String) errorOf(String source) {
  final c = compileOne(source);
  final errors = c.diagnostics.where((d) => d.isError).toList();
  expect(errors, hasLength(1), reason: errors.join('\n'));
  return (errors.single.code.id, errors.single.message);
}

void main() {
  group('inference', () {
    test('numerals take the type of the other operand', () {
      final c = compileOne('theorem t(x ∈ ℝ): x + 1 > 0');
      final t = declNamed(c, 'M', 't') as IrTheorem;
      final lits = <IrNatLit>[];
      visitTerm(t.statement, (x, _) {
        if (x is IrNatLit) lits.add(x);
      });
      expect(lits.map((l) => l.type), everyElement(Prelude.real.term));
    });

    test('unconstrained numerals default to ℕ, decimals to ℝ', () {
      final c = compileOne('definition n: 7\ndefinition r: 2.5');
      expect((declNamed(c, 'M', 'n') as IrDefinition).type, Prelude.nat.term);
      expect((declNamed(c, 'M', 'r') as IrDefinition).type, Prelude.real.term);
    });

    test('mixed numeric types are coerced up the tower', () {
      final c = compileOne('theorem t(n ∈ ℕ, x ∈ ℝ): n + x = x + n');
      expectClean(c);
      final t = declNamed(c, 'M', 't') as IrTheorem;
      final coercions = <IrCoe>[];
      visitTerm(t.statement, (x, _) {
        if (x is IrCoe) coercions.add(x);
      });
      expect(coercions, hasLength(2));
      expect(
        coercions.map((c) => c.targetType),
        everyElement(Prelude.real.term),
      );
      expect(
        statementOf('theorem t(n ∈ ℕ, x ∈ ℝ): n + x = x + n'),
        'n: ℕ, x: ℝ ⊢ ↑n + x = x + ↑n',
      );
    });

    test('λ parameter types come from the expected type', () {
      final c = compileOne('definition add → (ℕ → ℕ → ℕ): λ a, b ↦ a + b');
      expectClean(c);
      final d = declNamed(c, 'M', 'add') as IrDefinition;
      expect(const IrPrinter().term(d.value), 'λ a: ℕ ↦ λ b: ℕ ↦ a + b');
    });

    test('∈ over a type binds, ∈ over a set bounds', () {
      expect(statementOf('theorem t: ∀ x ∈ ℕ: x ≥ 0'), '⊢ ∀ x: ℕ: x ≥ 0');
      expect(
        statementOf('definition S → Set(ℕ): {1}\ntheorem t: ∀ x ∈ S: x ≥ 1'),
        '⊢ ∀ x ∈ S: x ≥ 1',
      );
    });

    test('a parameter over a set adds a membership hypothesis', () {
      expect(
        statementOf('definition S → Set(ℕ): {1}\ntheorem t(x ∈ S): x ≥ 1'),
        'x: ℕ, hx: x ∈ S ⊢ x ≥ 1',
      );
    });

    test('a given line `a ∈ S` with a bound `a` is a hypothesis', () {
      expect(
        statementOf(
          'definition S → Set(ℕ): {1}\n'
          'theorem t:\n    given:\n        a ∈ ℕ\n        a ∈ S\n'
          '    prove:\n        a ≥ 1',
        ),
        'a: ℕ, h₁: a ∈ S ⊢ a ≥ 1',
      );
    });

    test('binders of typeclass type are instance binders', () {
      final c = compileOne('theorem t(G: Type, g: Group(G), x: G): x = x');
      final t = declNamed(c, 'M', 't') as IrTheorem;
      expect(t.context.map((e) => e.kind), [
        ContextKind.variable,
        ContextKind.instance,
        ContextKind.variable,
      ]);
    });

    test('→ between types is a function type, between props implication', () {
      final c = compileOne(
        'definition F → Type: ℕ → ℕ\ntheorem t(P, Q: Prop): P → Q → P',
      );
      expectClean(c);
      expect((declNamed(c, 'M', 'F') as IrDefinition).value, isA<IrPi>());
      final t = declNamed(c, 'M', 't') as IrTheorem;
      expect(t.statement, isA<IrBinary>());
    });

    test('projections are typed by the structure, parameters substituted', () {
      final c = compileOne(
        'structure Pair(α: Type):\n    fst: α\n    snd: α\n'
        'theorem t(p: Pair(ℝ)): p.fst + p.snd = p.snd + p.fst',
      );
      expectClean(c);
    });

    test('a recursive definition refers to itself through its type', () {
      final c = compileOne(
        'definition f(n ∈ ℕ) → ℕ:\n    match n:\n        0 ↦ 1\n'
        '        k + 1 ↦ 2 * f(k)',
      );
      expectClean(c);
      expect((declNamed(c, 'M', 'f') as IrDefinition).recursive, isTrue);
    });

    test('unknown types are left to Lean with an info, never guessed', () {
      final c = compileOne('theorem t: ∀ x: x = x');
      expect(errorCodes(c), isEmpty);
      expect(c.diagnostics.map((d) => d.code.id), containsAll(['PL3900']));
      final t = declNamed(c, 'M', 't') as IrTheorem;
      expect((t.statement as IrQuant).binder.type, isA<IrHole>());
    });
  });

  group('errors', () {
    final cases = <String, (String, String, String)>{
      'adding a set to a number': (
        'definition S → Set(ℕ): {1}\ntheorem t(x ∈ ℕ): x + S = x',
        'PL3001',
        // A leaf of an arithmetic tree is coerced as any term is (since
        // 0.24.0): the message names the type it is expected at.
        "'S' has type Set(ℕ), but ℕ is expected",
      ),
      'a non-proposition as statement': (
        'theorem t(x ∈ ℕ): x + 1',
        'PL3009',
        "expected a proposition, but 'x + 1' has type ℕ",
      ),
      'applying a non-function': (
        'theorem t(x ∈ ℕ): x(1) = 1',
        'PL3002',
        "'x' has type ℕ, so it cannot be applied",
      ),
      'too many arguments': (
        'definition f(x ∈ ℕ) → ℕ: x\ntheorem t: f(1, 2) = 1',
        'PL3003',
        'too many arguments: expected 1, given 2',
      ),
      'membership in a non-set': (
        'theorem t(x, y ∈ ℕ): x ∈ y',
        'PL3010',
        "expected a set, but 'y' has type ℕ",
      ),
      'binding over a non-type non-set': (
        'theorem t(n ∈ ℕ): ∀ x ∈ n: x = x',
        'PL3005',
        "'n' has type ℕ, which is neither a type nor a set",
      ),
      'unknown field': (
        'structure P:\n    x: ℝ\ntheorem t(p: P): p.z = 0',
        'PL3006',
        "structure 'P' has no field 'z'",
      ),
      'recursion without a result type': (
        'definition f(n ∈ ℕ): f(n)',
        'PL3008',
        "'f' refers to itself",
      ),
      'invalid pattern': (
        'definition f(n ∈ ℕ) → ℕ:\n    match n:\n        n * 2 ↦ 0\n',
        'PL2015',
        "'n * 2' is not a valid pattern",
      ),
      // Sequences are indexed (`a[i]` is `a(i)`); anything else is not.
      'indexing a non-sequence': (
        'theorem t(x ∈ ℕ): x[0] = 0',
        'PL2017',
        'indexes a sequence',
      ),
      'a non-type after a colon': (
        'theorem t(x ∈ ℕ, y: x): y = y',
        'PL3004',
        "expected a type, but 'x' has type ℕ",
      ),
    };
    cases.forEach((label, c) {
      test(label, () {
        final (code, message) = errorOf(c.$1);
        expect(code, c.$2);
        expect(message, contains(c.$3));
      });
    });
  });

  group('structures and instances', () {
    const structure =
        'law comm(α: Type, op: α → α → α): ∀ a, b ∈ α: op(a, b) = op(b, a)\n'
        'structure Magma:\n'
        '    carrier: Type\n'
        '    op: carrier → carrier → carrier\n'
        '    laws:\n'
        '        comm(carrier, op)\n';

    test('law references must match the law arity', () {
      expect(
        errorOf(
          'law comm(α: Type): true\nstructure S:\n    laws:\n        comm\n',
        ).$1,
        'PL2012',
      );
    });

    test('instance obligations are instantiated and β-reduced', () {
      final c = compileOne(
        '${structure}instance M1: Magma:\n'
        '    carrier := ℤ\n    op := λ a, b ↦ a * b\n'
        '    laws:\n        comm: strategy automatic\n',
      );
      expectClean(c);
      final o = moduleNamed(c, 'M').obligations.single;
      expect(o.origin, isA<InstanceLawOrigin>());
      expect(o.status, ObligationStatus.candidate);
      expect(
        const IrPrinter().term(o.goal),
        'comm(ℤ, λ a: ℤ ↦ λ b: ℤ ↦ a * b)',
      );
    });

    test('missing and unknown instance fields', () {
      expect(
        errorOf('${structure}instance M1: Magma:\n    carrier := ℤ\n').$1,
        'PL2011',
      );
      expect(
        errorOf(
          '${structure}instance M1: Magma:\n    carrier := ℤ\n'
          '    op := λ a, b ↦ a\n    extra := 1\n',
        ).$1,
        'PL2010',
      );
    });

    test('an unproved law is an open obligation', () {
      final c = compileOne(
        '${structure}instance M1: Magma:\n'
        '    carrier := ℤ\n    op := λ a, b ↦ a + b\n',
      );
      expectClean(c);
      expect(
        moduleNamed(c, 'M').obligations.single.status,
        ObligationStatus.open,
      );
    });

    test('extends brings the parent fields into scope', () {
      final c = compileOne(
        'structure Carrier:\n    carrier: Type\n'
        'structure Pointed extends Carrier:\n    point: carrier\n',
      );
      expectClean(c);
      final s = declNamed(c, 'M', 'Pointed') as IrStructure;
      expect(s.fields.map((f) => f.name), ['carrier', 'point']);
    });
  });
}
