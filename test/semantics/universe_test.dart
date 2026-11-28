// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Universe polymorphism: `Type(u)`, `Sort(u)`, level expressions, and the
/// `universe` declarations of the generated Lean.
void main() {
  IrTerm paramType(String source) {
    final c = compileOne(source);
    expectClean(c);
    return (declNamed(c, 'M', 'f') as IrDefinition).params.first.binder.type;
  }

  test('Type(u) is Sort(u + 1); Sort(u) is Sort(u)', () {
    expect(
      paramType('definition f({α: Type(u)}, x: α) → α: x\n'),
      const IrSort(LevelSucc(LevelParam('u'))),
    );
    expect(
      paramType('definition f({α: Sort(u)}, x: α) → α: x\n'),
      const IrSort(LevelParam('u')),
    );
  });

  test('concrete levels are the plain sorts', () {
    expect(
      hashOf('definition f({α: Type(0)}, x: α) → α: x', 'f'),
      hashOf('definition f({α: Type}, x: α) → α: x', 'f'),
    );
    expect(
      hashOf('definition f(p: Sort(0)) → Sort(0): p', 'f'),
      hashOf('definition f(p: Prop) → Prop: p', 'f'),
    );
  });

  test('level expressions: u + 1 and max(u, v)', () {
    expect(
      paramType('definition f({α: Sort(max(u, v + 1))}, x: α) → α: x\n'),
      const IrSort(LevelMax(LevelParam('u'), LevelSucc(LevelParam('v')))),
    );
  });

  test('something else as a level is an error with a hint', () {
    final c = compileOne('definition f({α: Type(1 + 1 + u)}, x: α) → α: x\n');
    expect(errorCodes(c), contains(SemanticCodes.unsupportedConstruct.id));
  });

  test('a polymorphic definition is used at any universe', () {
    expectClean(
      compileOne(
        'definition identity({α: Sort(u)}, x: α) → α: x\n'
        'theorem a(n ∈ ℕ): identity(n) = n\n'
        'theorem b: identity(ℕ) = ℕ\n',
      ),
    );
  });

  test('the generated Lean declares the universes and prints the sorts', () {
    final c = compileOne(
      'definition pair({α: Type(u)}, {β: Sort(max(u, v))}, a: α, b: β) → α: a\n',
    );
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(lean, contains('universe u v\n'));
    expect(lean, contains('{α : Type u} {β : Sort (max u v)}'));
  });
}
