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

  group('`List`\'s constructors (since 0.59.0)', () {
    const len =
        'definition len(xs: List(ℕ)) → ℕ:\n'
        '    match xs:\n'
        '        nil ↦ 0\n'
        '        cons(_, rest) ↦ len(rest) + 1\n';

    String leanOf(Compilation c) {
      final env = c.environment;
      return LeanCodegen(
        typeOf: (r) => env[r]?.type,
        structureOf: env.structure,
        externOf: env.extern,
        planner: ProofPlanner(),
      ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    }

    test('are patterns of a list, and Lean\'s `List.nil`/`List.cons`', () {
      final c = compileOne(len);
      expectClean(c);
      expect((declNamed(c, 'M', 'len') as IrDefinition).recursive, isTrue);
      expect(
        leanOf(c),
        contains('| List.nil => 0 | List.cons _ rest => len rest + 1'),
      );
    });

    test('build lists, their element type inferred', () {
      final c = compileOne(
        '${len}theorem two: len(cons(1, cons(2, nil))) = 2\n',
      );
      expectClean(c);
      expect(leanOf(c), contains('M.len (List.cons 1 (List.cons 2 List.nil))'));
    });

    test('are read by their qualified names too (0.127.0)', () {
      // As imports print them; before, a field `cons` of the type `List`.
      final c = compileOne(
        '${len}theorem two: len(List.cons(1, List.cons(2, List.nil))) = 2\n'
        'theorem same: List.cons(1, List.nil) = cons(1, nil)\n',
      );
      expectClean(c);
      expect(leanOf(c), contains('M.len (List.cons 1 (List.cons 2 List.nil))'));
      expect(
        leanOf(c),
        contains('List.cons 1 List.nil = List.cons 1 List.nil'),
      );
    });

    test(
      'by a qualified name, not where the module declares its own `List`',
      () {
        final c = compileOne(
          'inductive List:\n'
          '    empty\n'
          'theorem bad: List.nil = List.nil\n',
        );
        expect(errorCodes(c), isNotEmpty);
      },
    );

    test('are the prelude inductive `List`, with its constructors', () {
      final env = compileOne(len).environment;
      const list = ConstRef.std('List');
      expect(env[list]!.decl, isA<IrInductive>());
      expect((env[list]!.decl as IrInductive).constructors.map((c) => c.name), [
        'nil',
        'cons',
      ]);
      expect(env.constructorOwners[const ConstRef.std('List.cons')], list);
      expect(env[const ConstRef.std('List.nil')]!.kind, ConstKind.constructor);
    });

    test('in a pattern of another type, `cons` binds a variable', () {
      // Before 0.59.0 any such name bound; a prelude constructor only
      // matches at its own type.
      expectClean(
        compileOne(
          'definition f(n ∈ ℕ) → ℕ:\n'
          '    match n:\n'
          '        cons ↦ cons + 1\n',
        ),
      );
    });

    test('a module\'s own `cons` comes first', () {
      final c = compileOne(
        'inductive Stack:\n'
        '    nil\n'
        '    cons(top ∈ ℕ, rest: Stack)\n'
        'definition depth(s: Stack) → ℕ:\n'
        '    match s:\n'
        '        nil ↦ 0\n'
        '        cons(_, r) ↦ depth(r) + 1\n',
      );
      expectClean(c);
      expect(leanOf(c), contains('| M.Stack.cons _ r => depth r + 1'));
    });

    test('a nested type through `List`, with a parameter', () {
      final c = compileOne(
        'inductive Rose(α: Type):\n'
        '    node(label: α, kids: List(Rose(α)))\n'
        'mutual definition size(r: Rose(ℕ)) → ℕ:\n'
        '    match r:\n'
        '        node(_, ks) ↦ sizes(ks) + 1\n'
        'mutual definition sizes(ks: List(Rose(ℕ))) → ℕ:\n'
        '    match ks:\n'
        '        nil ↦ 0\n'
        '        cons(r, rest) ↦ size(r) + sizes(rest)\n',
      );
      expectClean(c);
      expect(
        leanOf(c),
        contains('| List.cons r rest => M.size r + sizes rest'),
      );
    });
  });
}
