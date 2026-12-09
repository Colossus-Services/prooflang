// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Projection externs (since 0.85.0): `extern … projects field N of Ctor`
/// states that the Lean constant is a structure's projection function,
/// so ProofLang's checker reduces it at that constructor where Lean's
/// does (`PLift.down (PLift.up x)` is `x`); the Lean backend checks the
/// claim with `rfl`.
void main() {
  // Lean's `PLift`, its constructor and its projection.
  const plift = '''
extern Wrap(α: Sort(u)) → Type(u) = PLift

extern WrapUp({α: Sort(u)}, down: α) → Wrap(α) = PLift.up

extern WrapDown({α: Sort(u)}, self: Wrap(α)) → α = PLift.down projects field 1 of WrapUp
''';

  group('syntax', () {
    test('parses, dumps and prints `projects field N of Ctor`', () {
      final c = compileOne(plift);
      expectClean(c);
      final ast = c.graph['M']!.parsed.module;
      final down = ast.declarations.whereType<ExternDecl>().last;
      expect(down.projectedField, 1);
      expect(down.projectedConstructor!.name, 'WrapUp');
      expect(down.fields, contains('projectedConstructor'));
      expect(
        const AstPrinter().printModule(ast),
        contains('= PLift.down projects field 1 of WrapUp\n'),
      );
      // Another extern's dump has no projection field.
      final up = ast.declarations.whereType<ExternDecl>().elementAt(1);
      expect(up.fields.containsKey('projectedField'), isFalse);
    });

    test('`projects` alone ends nothing: it must be followed by `field`', () {
      final c = compileOne(
        'extern F(n ∈ ℕ) → ℕ = F from A.B projects 1 of G\n',
      );
      expect(c.hasErrors, isTrue);
    });

    test("the field is a numeral, followed by 'of'", () {
      expect(
        compileOne('extern F(n ∈ ℕ) → ℕ = F projects field x of G\n').hasErrors,
        isTrue,
      );
      expect(
        compileOne('extern F(n ∈ ℕ) → ℕ = F projects field 1 G\n').hasErrors,
        isTrue,
      );
    });
  });

  group('elaboration', () {
    test('the clause is the constructor and the field from 0', () {
      final c = compileOne(plift);
      final down = declNamed(c, 'M', 'WrapDown') as IrExtern;
      expect(
        down.projection,
        const IrExternProjection(ConstRef('M', 'WrapUp'), 0),
      );
      expect((declNamed(c, 'M', 'WrapUp') as IrExtern).projection, isNull);
    });

    test('a constructor that is no extern is an error', () {
      final c = compileOne('''
definition up(n ∈ ℕ) → ℕ: n

extern Down(n ∈ ℕ) → ℕ = Down projects field 1 of up
''');
      expect(errorCodes(c), contains('PL2020'));
    });

    test('a field the constructor does not have is an error', () {
      // `WrapUp` has one field after the structure's one parameter.
      for (final field in [0, 2]) {
        final c = compileOne(
          plift.replaceFirst('projects field 1', 'projects field $field'),
        );
        expect(errorCodes(c), contains('PL2020'), reason: 'field $field');
      }
    });

    test('a parameter or the extern itself is no constructor', () {
      final param = compileOne('''
$plift
extern Down2({α: Sort(u)}, WrapUp: Wrap(α)) → α = PLift.down projects field 1 of WrapUp
''');
      expect(errorCodes(param), contains('PL2020'));
      final self = compileOne(
        'extern Down(n ∈ ℕ) → ℕ = Down projects field 1 of Down\n',
      );
      expect(errorCodes(self), ['PL2020']);
    });

    test('an extern with no parameter projects nothing', () {
      final c = compileOne('''
extern Up(n ∈ ℕ) → ℕ = Up

extern Down → ℕ = Down projects field 1 of Up
''');
      expect(errorCodes(c), contains('PL2020'));
    });

    test('the hash leaves the clause out', () {
      final opaque = plift.replaceFirst(' projects field 1 of WrapUp', '');
      expect(hashOf(plift, 'WrapDown'), hashOf(opaque, 'WrapDown'));
    });

    test('the IR JSON has the projection only when there is one', () {
      final c = compileOne(plift);
      expect(IrJson.decl(declNamed(c, 'M', 'WrapDown'), null)['projection'], {
        'constructor': {'module': 'M', 'name': 'WrapUp'},
        'field': 0,
      });
      expect(
        IrJson.decl(
          declNamed(c, 'M', 'WrapUp'),
          null,
        ).containsKey('projection'),
        isFalse,
      );
    });
  });

  group('unification', () {
    // `i` and `j` are of types equal only once the projection reduces.
    const sameFin = '''
theorem same(n ∈ ℕ, i: Fin(WrapDown(WrapUp(n))), j: Fin(n)): i = j
''';

    test('a projection at its constructor is its field', () {
      final c = compileOne('$plift\n$sameFin');
      expectClean(c);
    });

    test('without the clause it is not', () {
      final opaque = plift.replaceFirst(' projects field 1 of WrapUp', '');
      final c = compileOne('$opaque\n$sameFin');
      expect(errorCodes(c), contains('PL3001'));
    });

    test('at another constructor it is not', () {
      final c = compileOne('''
$plift
extern WrapOther({α: Sort(u)}, down: α) → Wrap(α) = WrapOther

theorem same(n ∈ ℕ, i: Fin(WrapDown(WrapOther(n))), j: Fin(n)): i = j
''');
      expect(errorCodes(c), contains('PL3001'));
    });

    test('a redex and its field hash alike', () {
      final redex = hashOf('''
$plift
theorem t(n ∈ ℕ): WrapDown(WrapUp(n)) = n
''', 't');
      final field = hashOf('''
$plift
theorem t(n ∈ ℕ): n = n
''', 't');
      expect(redex, field);
    });
  });

  test("another module's constructor brings its universes", () {
    // `WrapUp` at `v` in `A`; the check in `B` binds `{α : Sort v}`, so
    // `B` must declare `v`.
    final c = compileSources({
      'proj/A.prooflang':
          'module A\n'
          'extern Wrap(α: Sort(w)) → Type(w) = PLift\n\n'
          'extern WrapUp({α: Sort(v)}, down: α) → Wrap(α) = PLift.up\n',
      'proj/B.prooflang':
          'module B\nimport A\n'
          'extern WrapDown({α: Sort(u)}, self: Wrap(α)) → α = PLift.down '
          'projects field 1 of WrapUp\n',
    });
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'B'), sourcePath: 'B.prooflang').text;
    expect(lean, contains('example {α : Sort v} (down : α) :'));
    expect(
      RegExp(r'universe [^\n]*\bv\b').hasMatch(lean),
      isTrue,
      reason: lean,
    );
  });

  test('the generated Lean checks the projection with rfl', () {
    final c = compileOne(plift);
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
        'example {α : Sort u} (down : α) :\n'
        '    @PLift.down α (@PLift.up α down) = down :=\n'
        '  rfl',
      ),
    );
  });
}
