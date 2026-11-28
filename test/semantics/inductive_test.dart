// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// `inductive` declarations, their constructors, and constructor patterns.
void main() {
  const tree =
      'inductive Tree(α: Type):\n'
      '    leaf\n'
      '    node(left: Tree(α), value ∈ α, right: Tree(α))\n';

  const size =
      'definition size(t: Tree(α)) → ℕ:\n'
      '    match t:\n'
      '        leaf ↦ 0\n'
      '        node(l, v, r) ↦ size(l) + 1 + size(r)\n';

  test('round-trip through the canonical printer', () {
    final r = parseString(tree);
    expect(r.diagnostics, isEmpty);
    final printed = const AstPrinter().printModule(r.module);
    expect(printed, tree);
    expect(parseString(printed).module, r.module);
  });

  test('`inductive` stays usable as an ordinary name', () {
    expectClean(compileOne('definition inductive(n ∈ ℕ) → ℕ: n\n'));
  });

  test('IR: parameters, and each constructor\'s fields', () {
    final c = compileOne(tree);
    expectClean(c);
    final t = declNamed(c, 'M', 'Tree') as IrInductive;
    expect(t.params.single.binder.name, 'α');
    expect(t.constructors.map((c) => c.name), ['leaf', 'node']);
    expect(t.constructors.first.fields, isEmpty);
    expect(t.constructors.last.fields.map((f) => f.binder.name), [
      'left',
      'value',
      'right',
    ]);
  });

  test('constructors are functions with the parameters implicit', () {
    final c = compileOne(tree);
    final node = c.environment[const ConstRef('M', 'Tree.node')]!;
    expect((node.type as IrPi).binder.info, BinderInfo.implicit);
    // Exported under the bare name as well.
    expect(c.environment.exportsOf('M')['node'], node.ref);
  });

  test('constructors build values; their parameters are inferred', () {
    expectClean(
      compileOne(
        '$tree'
        'definition one → Tree(ℕ): node(leaf, 1, leaf)\n',
      ),
    );
  });

  test('a recursive definition by constructor patterns', () {
    final c = compileOne('$tree$size');
    expectClean(c);
    expect((declNamed(c, 'M', 'size') as IrDefinition).recursive, isTrue);
  });

  test('a pattern with the wrong number of arguments is an error', () {
    final c = compileOne(
      '$tree'
      'definition bad(t: Tree(ℕ)) → ℕ:\n'
      '    match t:\n'
      '        leaf ↦ 0\n'
      '        node(l, r) ↦ 1\n',
    );
    expect(errorCodes(c), contains(SemanticCodes.invalidPattern.id));
  });

  test('a pattern of another type is an error', () {
    final c = compileOne(
      '$tree'
      'definition bad(n ∈ ℕ) → ℕ:\n'
      '    match n:\n'
      '        leaf ↦ 0\n'
      '        k ↦ 1\n',
    );
    expect(errorCodes(c), contains(TypeCodes.typeMismatch.id));
  });

  test('a duplicate constructor is an error', () {
    final c = compileOne('inductive T:\n    a\n    a\n');
    expect(errorCodes(c), contains(SemanticCodes.duplicateDeclaration.id));
  });

  test('a local named like a constructor binds, not matches', () {
    // `leaf` is a parameter here, so `leaf ↦ …` is not the constructor.
    expectClean(
      compileOne(
        '$tree'
        'definition f(leaf ∈ ℕ, t: Tree(ℕ)) → ℕ:\n'
        '    match t:\n'
        '        x ↦ leaf\n',
      ),
    );
  });

  group('wildcard `_`', () {
    String lean(String source) {
      final c = compileOne(source);
      expectClean(c);
      final env = c.environment;
      return LeanCodegen(
        typeOf: (r) => env[r]?.type,
        structureOf: env.structure,
        externOf: env.extern,
        planner: ProofPlanner(),
      ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    }

    test('an unused pattern variable `_` stays `_` in Lean', () {
      final out = lean(
        '$tree'
        'definition size(t: Tree(α)) → ℕ:\n'
        '    match t:\n'
        '        leaf ↦ 0\n'
        '        node(l, _, r) ↦ size(l) + 1 + size(r)\n',
      );
      expect(out, contains('| M.Tree.node l _ r =>'));
    });

    test('a λ binder `_` stays `_` in Lean', () {
      final out = lean('definition k → (ℕ → ℕ): λ _ ∈ ℕ ↦ 0\n');
      expect(out, contains('fun (_ : ℕ) => 0'));
    });

    test('`_` cannot be referenced', () {
      final c = compileOne(
        '$tree'
        'definition f(t: Tree(ℕ)) → ℕ:\n'
        '    match t:\n'
        '        leaf ↦ 0\n'
        '        node(l, _, r) ↦ _\n',
      );
      expect(errorCodes(c), contains(SemanticCodes.unknownName.id));
    });
  });

  test('the generated Lean is an inductive with typed constructors', () {
    final c = compileOne('$tree$size');
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(
      lean,
      contains(
        'inductive Tree (α : Type) where\n'
        '  | leaf : Tree α\n'
        '  | node (left : Tree α) (value : α) (right : Tree α) : Tree α\n',
      ),
    );
    expect(lean, contains('| M.Tree.node l v r => (size l + 1) + size r'));
  });
}
