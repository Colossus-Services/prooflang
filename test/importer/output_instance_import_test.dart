// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'package:prooflang/src/cli/import_command.dart';
import 'package:prooflang/src/importer/lean_export.dart';
import 'package:prooflang/src/importer/lean_to_ir.dart';
import 'package:test/test.dart';

/// What ProofLang cannot leave to Lean (since 0.138.0): which of two
/// instances a class with an output argument is at (`r • x` at `h₁` or at
/// `h₂`, `IsScalarTower.Algebra.ext`), and a universe a constant's type does
/// not mention (`Small.{w} α`).
void main() {
  /// A Lean constant node, at universe [levels].
  Map<String, Object?> leanConst(
    String name, [
    List<Object> levels = const [],
  ]) => {'k': 'const', 'n': name, 'ls': levels};

  /// The Lean constant [name] applied to [args].
  Map<String, Object?> app(String name, List<Object> args) {
    Object e = leanConst(name);
    for (final a in args) {
      e = {'k': 'app', 'f': e, 'a': a};
    }
    return e as Map<String, Object?>;
  }

  /// The de Bruijn variable [index].
  Map<String, Object?> bvar(int index) => {'k': 'bvar', 'i': index};

  /// The Π (or `∀`) over [binders], each a name, a type and Lean's binder
  /// info, ending in [body].
  Map<String, Object?> pis(
    List<(String, Object, String)> binders,
    Map<String, Object?> body,
  ) => binders.reversed.fold(
    body,
    (b, p) => {'k': 'pi', 'n': p.$1, 'bi': p.$3, 't': p.$2, 'b': b},
  );

  const explicit = 'default', implicit = 'implicit', instance = 'instImplicit';
  const type = {
    'k': 'sort',
    'l': {
      'k': 'succ',
      'l': {'k': 'zero'},
    },
  };
  const prop = {
    'k': 'sort',
    'l': {'k': 'zero'},
  };

  /// A constant of [kind] named [name] with Lean type [type].
  Map<String, Object?> decl(
    String name,
    String kind,
    Object type, {
    List<String> levels = const [],
  }) => {
    'name': name,
    'kind': kind,
    'module': 'Foo',
    'levelParams': levels,
    'type': type,
  };

  ImportedModule convert(
    Map<String, Object?> theorem,
    List<Map<String, Object?>> constants,
  ) => LeanToIr(
    LeanExport.fromJson({
      'version': 1,
      'module': 'Foo',
      'declarations': [theorem],
      'constants': constants,
    }),
    module: 'Imported',
  ).convert();

  test('an instance beside another of its class is stated, whatever the '
      'output', () {
    final constants = [
      // class Foo.Act (S A : Type), as `Algebra`.
      decl(
        'Foo.Act',
        'inductive',
        pis([('S', type, explicit), ('A', type, explicit)], type),
      ),
      // class Foo.HAct (S A : Type) (B : outParam Type), as `HSMul`.
      decl(
        'Foo.HAct',
        'inductive',
        pis([
          ('S', type, explicit),
          ('A', type, explicit),
          ('B', app('outParam', [type]), explicit),
        ], type),
      ),
      // Foo.toHAct {S A : Type} [Act S A] : HAct S A A, as `instHSMul`.
      decl(
        'Foo.toHAct',
        'definition',
        pis([
          ('S', type, implicit),
          ('A', type, implicit),
          ('i', app('Foo.Act', [bvar(1), bvar(0)]), instance),
        ], app('Foo.HAct', [bvar(2), bvar(1), bvar(1)])),
      ),
      // Foo.act {S A : Type} {B : outParam Type} [HAct S A B] (s : S)
      // (a : A) : B, as `HSMul.hSMul`.
      decl(
        'Foo.act',
        'definition',
        pis([
          ('S', type, implicit),
          ('A', type, implicit),
          ('B', app('outParam', [type]), implicit),
          ('self', app('Foo.HAct', [bvar(2), bvar(1), bvar(0)]), instance),
          ('s', bvar(3), explicit),
          ('a', bvar(3), explicit),
        ], bvar(3)),
      ),
    ];
    // ∀ S A (h₁ h₂ : Act S A) (s : S) (a : A), act s a = act s a, the left
    // side at h₁ and the right at h₂.
    Map<String, Object?> act(int h) => app('Foo.act', [
      bvar(5),
      bvar(4),
      bvar(4),
      app('Foo.toHAct', [bvar(5), bvar(4), bvar(h)]),
      bvar(1),
      bvar(0),
    ]);
    final m = convert(
      decl(
        'Foo.t',
        'theorem',
        pis([
          ('S', type, explicit),
          ('A', type, explicit),
          ('h₁', app('Foo.Act', [bvar(1), bvar(0)]), explicit),
          ('h₂', app('Foo.Act', [bvar(2), bvar(1)]), explicit),
          ('s', bvar(3), explicit),
          ('a', bvar(3), explicit),
        ], app('Eq', [bvar(4), act(3), act(2)])),
      ),
      constants,
    );
    expect(m.problems, isEmpty);
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(outcome.source, contains('FooToHAct{h₁}'));
    expect(outcome.source, contains('FooToHAct{h₂}'));
  });

  test('a constant whose type does not mention a universe is refused', () {
    // class Foo.Small.{w} (α : Type) : Prop.
    final m = convert(
      decl(
        'Foo.t',
        'theorem',
        pis([
          ('α', type, explicit),
          (
            'i',
            {
              'k': 'app',
              'f': leanConst('Foo.Small', const [
                {'k': 'param', 'n': 'w'},
              ]),
              'a': bvar(0),
            },
            explicit,
          ),
        ], leanConst('True')),
        levels: const ['w'],
      ),
      [
        decl(
          'Foo.Small',
          'inductive',
          pis([('α', type, explicit)], prop),
          levels: const ['w'],
        ),
      ],
    );
    expect(m.theorems, isEmpty);
    expect(
      '${m.problems.single}',
      contains(
        'Foo.Small has the universe level w, which its type does not '
        'mention',
      ),
    );
  });
}
