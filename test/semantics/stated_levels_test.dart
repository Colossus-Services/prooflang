// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Stated universe levels (since 0.142.0): `extern Small.{w, v}(α: Type(v))`
/// declares the constant's universe parameters in Lean's order, and
/// `Small.{w, v}(α)` states them, for a level nothing else tells.
void main() {
  const small = 'extern Small.{w, v}(α: Type(v)) → Prop = Small\n';
  const cardinal = 'extern Card.{u} → Type(u + 1) = Cardinal\n';

  /// The level messages of [source], one line each.
  List<String> levelErrors(String source) => [
    for (final d in compileOne(source).diagnostics)
      if (d.code == SemanticCodes.invalidLevels) d.message,
  ];

  /// The generated Lean of the loose module [source].
  String leanOf(String source) {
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

  group('a use', () {
    test('states the levels in the declared order', () {
      final c = compileOne('${small}theorem t(α: Type(v)): Small.{w, v}(α)\n');
      expectClean(c);
      final t = declNamed(c, 'M', 't') as IrTheorem;
      expect((appSpine(t.statement).$1 as IrConst).levels, const [
        LevelParam('w'),
        LevelParam('v'),
      ]);
    });

    test('at other levels is another statement', () {
      String at(String levels) =>
          hashOf('${small}theorem t(α: Type(v)): Small$levels(α)', 't');
      expect(at('.{w, v}'), isNot(at('.{v, v}')));
      expect(at('.{w, v}'), isNot(at('')));
    });

    test('types its arguments at them', () {
      // `α` is in `Type(v)`, not `Type(w)`.
      expect(
        errorCodes(
          compileOne('${small}theorem t(α: Type(v)): Small.{v, w}(α)\n'),
        ),
        isNotEmpty,
      );
    });

    test('unfolds at them', () {
      // `Big.{v}` is `Card.{v}`, not `Card.{w}`: an error here, before Lean.
      const big =
          '${cardinal}extern Big.{u} → Type(u + 1) = Foo.Big '
          'unfolds to Card.{u}\n';
      expectClean(
        compileOne('${big}theorem t(a: Big.{v}, b: Card.{v}): a = b\n'),
      );
      expect(
        errorCodes(
          compileOne('${big}theorem t(a: Big.{v}, b: Card.{w}): a = b\n'),
        ),
        isNotEmpty,
      );
    });

    test('of no arguments has its type at them', () {
      expectClean(
        compileOne(
          '${cardinal}definition f(c: Card.{u}) → Card.{u}: c\n'
          'theorem t(c: Card.{u + 1}): f(c) = c\n',
        ),
      );
      expect(
        errorCodes(
          compileOne(
            '${cardinal}theorem t(c: Card.{u}, d: Card.{u + 1}): c = d\n',
          ),
        ),
        isNotEmpty,
      );
    });
  });

  group('is refused (PL2021)', () {
    test('for a constant that declares none', () {
      expect(
        levelErrors(
          'extern Small(α: Type(v)) → Prop = Small\n'
          'theorem t(α: Type(v)): Small.{w, v}(α)\n',
        ),
        [contains("'Small' takes no universe level")],
      );
    });

    test('in another number than declared', () {
      expect(levelErrors('${small}theorem t(α: Type(v)): Small.{w}(α)\n'), [
        contains('has 2 universe parameters (w, v), but 1 level is stated'),
      ]);
    });

    test('when an extern declares one twice', () {
      expect(levelErrors('extern Small.{v, v}(α: Type(v)) → Prop = Small\n'), [
        contains("'v' is declared twice"),
      ]);
    });

    test("when an extern leaves out one of its type's", () {
      expect(levelErrors('extern Small.{w}(α: Type(v)) → Prop = Small\n'), [
        contains('without v, which its type mentions'),
      ]);
    });
  });

  group('the generated Lean', () {
    test('states them, and declares their universes', () {
      final lean = leanOf(
        '${small}theorem t(α: Type(v)): Small.{w, v}(α) → α = α\n'
        'proof t: by: exact fun _ => rfl\n',
      );
      expect(lean, contains('Small.{w, v} α'));
      expect(
        RegExp(r'^universe .*$', multiLine: true).stringMatch(lean),
        allOf(contains('v'), contains('w')),
      );
    });

    test('states none where the source states none', () {
      final lean = leanOf(
        '${small}theorem t(α: Type(v)): Small(α) → α = α\n'
        'proof t: by: exact fun _ => rfl\n',
      );
      expect(lean, contains('Small α →'));
    });
  });
}
