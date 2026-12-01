// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// `mutual definition` and `mutual theorem` (since 0.53.0): groups,
/// elaboration, the Lean they become, and the mutual induction a group's
/// `strategy induction` is.
void main() {
  const forest =
      'mutual inductive Tree:\n'
      '    node(label: ℕ, children: Forest)\n'
      '\n'
      'mutual inductive Forest:\n'
      '    nil\n'
      '    cons(first: Tree, rest: Forest)\n'
      '\n'
      'mutual definition size(t: Tree) → ℕ:\n'
      '    match t:\n'
      '        node(_, f) ↦ sizeF(f) + 1\n'
      '\n'
      'mutual definition sizeF(f: Forest) → ℕ:\n'
      '    match f:\n'
      '        nil ↦ 0\n'
      '        cons(t, g) ↦ size(t) + sizeF(g)\n';

  const theorems =
      'mutual theorem size_pos(t: Tree): 0 < size(t)\n'
      '\n'
      'mutual theorem sizeF_nonneg(f: Forest): 0 ≤ sizeF(f)\n'
      '\n'
      'proof size_pos: strategy induction(on = t)\n'
      '\n'
      'proof sizeF_nonneg: strategy induction(on = f)\n';

  String lean(Compilation c) {
    final env = c.environment;
    return LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
  }

  test('mutual definitions parse, print back and call each other', () {
    final parsed = parseString('module M\n\n$forest$theorems');
    expect(parsed.diagnostics, isEmpty);
    final printed = const AstPrinter().printModule(parsed.module);
    expect(printed, contains('mutual definition size(t: Tree) → ℕ:'));
    expect(printed, contains('mutual theorem size_pos(t: Tree): '));
    // And reads back as the same module.
    expect(parseString(printed).module, parsed.module);
    final c = compileOne(forest);
    expectClean(c);
    final size = declNamed(c, 'M', 'size') as IrDefinition;
    final sizeF = declNamed(c, 'M', 'sizeF') as IrDefinition;
    // One group; each calls the other, so both are recursive.
    expect(size.mutualGroup, isNotNull);
    expect(size.mutualGroup, sizeF.mutualGroup);
    expect(size.recursive, isTrue);
    expect(sizeF.recursive, isTrue);
  });

  test('a mutual group is one Lean `mutual … end` block', () {
    final text = lean(compileOne(forest));
    final defs = text.indexOf('def size');
    final mutual = text.lastIndexOf('mutual', defs);
    expect(mutual, greaterThan(text.indexOf('end', text.indexOf('inductive'))));
    expect(text.indexOf('end', defs), greaterThan(text.indexOf('def sizeF')));
  });

  test('a member without a result type is an error', () {
    final c = compileOne(
      '${forest}mutual definition depth(t: Tree):\n'
      '    match t:\n'
      '        node(_, f) ↦ 0\n',
    );
    expect(errorCodes(c), contains(TypeCodes.recursionNeedsType.id));
  });

  test('a proof between mutual theorems ends their group', () {
    final c = compileOne('$forest$theorems');
    expectClean(c);
    final pos = declNamed(c, 'M', 'size_pos') as IrTheorem;
    final nonneg = declNamed(c, 'M', 'sizeF_nonneg') as IrTheorem;
    expect(pos.mutualGroup, nonneg.mutualGroup);
    final c2 = compileOne(
      '${forest}mutual theorem a(t: Tree): 0 < size(t)\n'
      'proof a: strategy induction(on = t)\n'
      'mutual theorem b(f: Forest): 0 ≤ sizeF(f)\n'
      'proof b: strategy induction(on = f)\n',
    );
    expectClean(c2);
    expect(
      (declNamed(c2, 'M', 'a') as IrTheorem).mutualGroup,
      isNot((declNamed(c2, 'M', 'b') as IrTheorem).mutualGroup),
    );
  });

  test('induction in a group: each case cites the theorem about its field', () {
    final c = compileOne('$forest$theorems');
    final pos = declNamed(c, 'M', 'size_pos') as IrTheorem;
    final proof = pos.proof! as IrMutualInductionProof;
    expect(proof.members.map((m) => m.theorem.name), [
      'size_pos',
      'sizeF_nonneg',
    ]);
    final node = proof.cases.single;
    // `node(label, children)`: the forest field's hypothesis is
    // `sizeF_nonneg` at it.
    expect(node.hypothesisFields, [1]);
    expect(node.hypothesisTheorems.single.name, 'sizeF_nonneg');
    final text = lean(c);
    expect(text, contains('match t with'));
    expect(text, contains('have ih₁ := M.sizeF_nonneg children'));
  });

  test('induction in a group needs one variable as the context', () {
    final c = compileOne(
      '${forest}mutual theorem a(t: Tree, n ∈ ℕ): n ≤ n + size(t)\n'
      'mutual theorem b(f: Forest): 0 ≤ sizeF(f)\n'
      'proof a: strategy induction(on = t)\n'
      'proof b: strategy induction(on = f)\n',
    );
    expect(errorCodes(c), contains(TypeCodes.typeMismatch.id));
  });

  test('two theorems of a group about one type are refused', () {
    final c = compileOne(
      '${forest}mutual theorem a(t: Tree): 0 < size(t)\n'
      'mutual theorem a2(t: Tree): 1 ≤ size(t)\n'
      'mutual theorem b(f: Forest): 0 ≤ sizeF(f)\n'
      'proof a: strategy induction(on = t)\n',
    );
    expect(errorCodes(c), contains(TypeCodes.typeMismatch.id));
  });
}
