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

  test('an instance built on one that a later binder hides is stated '
      '(since 0.141.0)', () {
    final constants = [
      // class Foo.Space (α : Type), as `UniformSpace`; Foo.Pair (α : Type).
      for (final name in ['Foo.Space', 'Foo.Pair'])
        decl(name, 'inductive', pis([('α', type, explicit)], type)),
      // Foo.pairSpace {α : Type} [Space α] : Space (Pair α).
      decl(
        'Foo.pairSpace',
        'definition',
        pis(
          [
            ('α', type, implicit),
            ('i', app('Foo.Space', [bvar(0)]), instance),
          ],
          app('Foo.Space', [
            app('Foo.Pair', [bvar(1)]),
          ]),
        ),
      ),
      // Foo.Near {α : Type} [Space α] (a : α) : Prop.
      decl(
        'Foo.Near',
        'definition',
        pis([
          ('α', type, implicit),
          ('i', app('Foo.Space', [bvar(0)]), instance),
          ('a', bvar(1), explicit),
        ], prop),
      ),
    ];
    // ∀ α [s₁ s₂ : Space α] (p : Pair α), Near p, at the space of pairs
    // built on the binder [space].
    String near(int space) {
      final m = convert(
        decl(
          'Foo.t',
          'theorem',
          pis(
            [
              ('α', type, explicit),
              ('s₁', app('Foo.Space', [bvar(0)]), instance),
              ('s₂', app('Foo.Space', [bvar(1)]), instance),
              ('p', app('Foo.Pair', [bvar(2)]), explicit),
            ],
            app('Foo.Near', [
              app('Foo.Pair', [bvar(3)]),
              app('Foo.pairSpace', [bvar(3), bvar(space)]),
              bvar(0),
            ]),
          ),
        ),
        constants,
      );
      expect(m.problems, isEmpty);
      final outcome = importAndCheck(m);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      return outcome.source;
    }

    // Left to search, both were built on `s₂`, the latest.
    expect(near(2), contains('FooNear{FooPairSpace{s₁}}(p)'));
    expect(near(1), contains('FooNear(p)'));

    // ∀ R A B [a : Alg R A] [b : Alg R B] (p : Pair A), Near p, at the space
    // built on `a`: `b` is at the same `R`, but of another algebra, and
    // hides nothing.
    final m = convert(
      decl(
        'Foo.t',
        'theorem',
        pis(
          [
            ('R', type, explicit),
            ('A', type, explicit),
            ('B', type, explicit),
            ('a', app('Foo.Alg', [bvar(2), bvar(1)]), instance),
            ('b', app('Foo.Alg', [bvar(3), bvar(1)]), instance),
            ('p', app('Foo.Pair', [bvar(3)]), explicit),
          ],
          app('Foo.Near', [
            app('Foo.Pair', [bvar(4)]),
            app('Foo.algSpace', [bvar(5), bvar(4), bvar(2)]),
            bvar(0),
          ]),
        ),
      ),
      [
        ...constants,
        // class Foo.Alg (R A : Type), as `Algebra`.
        decl(
          'Foo.Alg',
          'inductive',
          pis([('R', type, explicit), ('A', type, explicit)], type),
        ),
        // Foo.algSpace {R A : Type} [Alg R A] : Space (Pair A).
        decl(
          'Foo.algSpace',
          'definition',
          pis(
            [
              ('R', type, implicit),
              ('A', type, implicit),
              ('i', app('Foo.Alg', [bvar(1), bvar(0)]), instance),
            ],
            app('Foo.Space', [
              app('Foo.Pair', [bvar(1)]),
            ]),
          ),
        ),
      ],
    );
    expect(m.problems, isEmpty);
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(outcome.source, contains('FooNear(p)'));
  });

  test('a constant whose type does not mention a universe states it', () {
    // class Foo.Small.{w} (α : Type) : Prop. Refused before 0.142.0.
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
    expect(m.problems, isEmpty);
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(
      outcome.source,
      allOf(
        contains('extern FooSmall.{w}(α: Type) → Prop = Foo.Small'),
        contains('FooSmall.{w}(α)'),
      ),
    );
  });
}
