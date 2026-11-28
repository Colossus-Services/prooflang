// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:prooflang/src/semantics/environment.dart';
import 'package:test/test.dart';

import 'support.dart';

/// User typeclasses: `class Name(params): …`, instances found by Lean's
/// instance search, and fields usable as global functions.
void main() {
  const monoid =
      'class MyMonoid(α: Type):\n'
      '    op: α → α → α\n'
      '    unit: α\n'
      '    laws:\n'
      '        left_unit: ∀ a ∈ α: op(unit, a) = a\n';

  test('round-trip through the canonical printer', () {
    final r = parseString(monoid);
    expect(r.diagnostics, isEmpty);
    final printed = const AstPrinter().printModule(r.module);
    expect(printed, monoid);
    expect(parseString(printed).module, r.module);
    expect((r.module.declarations.single as StructureDecl).isClass, isTrue);
  });

  test('`class` stays usable as an ordinary name', () {
    expectClean(compileOne('definition class(n ∈ ℕ) → ℕ: n\n'));
  });

  test('a class is hashed apart from the same structure', () {
    expect(
      hashOf(monoid, 'MyMonoid'),
      isNot(hashOf(monoid.replaceFirst('class', 'structure'), 'MyMonoid')),
    );
  });

  test('fields are global functions with implicit params and an instance', () {
    final c = compileOne(monoid);
    expectClean(c);
    final op = c.environment[const ConstRef('M', 'MyMonoid.op')]!;
    expect(op.kind, ConstKind.classField);
    final t = op.type as IrPi;
    expect(t.binder.info, BinderInfo.implicit); // {α}
    expect((t.body as IrPi).binder.info, BinderInfo.instance); // [self]
    // The bare name is exported too.
    expect(c.environment.exportsOf('M')['op'], op.ref);
  });

  test('a binder of class type is an instance binder', () {
    final c = compileOne(
      '$monoid'
      'theorem t(α: Type, inst: MyMonoid(α), a ∈ α): op(unit, a) = a\n',
    );
    expectClean(c);
    final t = declNamed(c, 'M', 't') as IrTheorem;
    expect(t.context[1].kind, ContextKind.instance);
  });

  test('a field used at a concrete type needs no instance argument', () {
    expectClean(compileOne('${monoid}theorem t(n ∈ ℕ): op(unit, n) = n\n'));
  });

  test('`MyMonoid.op` names the field explicitly', () {
    expectClean(
      compileOne('${monoid}theorem t(n ∈ ℕ): MyMonoid.op(unit, n) = n\n'),
    );
  });

  test('a field name the module already declares is not aliased', () {
    final c = compileOne('definition op → ℕ: 0\n$monoid');
    expectClean(c);
    expect(c.environment.exportsOf('M')['op'], const ConstRef('M', 'op'));
  });

  test('class fields are usable from an importing module', () {
    final c = compileSources({
      'proj/A.prooflang': 'module A\n$monoid',
      'proj/B.prooflang':
          'module B\nimport A\n'
          'theorem t(n ∈ ℕ): op(unit, n) = n\n',
    });
    expectClean(c);
  });

  test('the generated Lean has class, instance and an instance binder', () {
    final c = compileOne(
      '$monoid'
      'instance NatAdd: MyMonoid(ℕ):\n'
      '    op := λ a, b ↦ a + b\n'
      '    unit := 0\n'
      '    laws:\n'
      '        left_unit: strategy automatic\n'
      'theorem t(α: Type, inst: MyMonoid(α), a ∈ α): op(unit, a) = a\n',
    );
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(lean, contains('class MyMonoid (α : Type) where'));
    expect(lean, contains('instance NatAdd : M.MyMonoid ℕ where'));
    expect(lean, contains('[inst : M.MyMonoid α]'));
    expect(lean, contains('M.MyMonoid.op (M.MyMonoid.unit) a = a'));
  });
}
