// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'package:prooflang/prooflang.dart';
import 'package:prooflang/src/cli/import_command.dart';
import 'package:prooflang/src/importer/lean_export.dart';
import 'package:prooflang/src/importer/lean_to_ir.dart';
import 'package:test/test.dart';

/// The importer's projection externs (since 0.85.0): a structure's
/// projection function (`PLift.down`, which the exporter marks with its
/// constructor and field) is imported as `extern … projects field N of
/// Ctor` when the import has its constructor, so a statement whose types
/// agree only once `PLift.down (PLift.up x)` reduces reads back
/// (`Equiv.psigmaEquivSigmaPLift_apply`).
void main() {
  // Hand-written exports, in the exporter's format.
  const one = {
    'k': 'succ',
    'l': {'k': 'zero'},
  };
  Map<String, Object?> c(String n, [List<Object> levels = const []]) => {
    'k': 'const',
    'n': n,
    'ls': levels,
  };
  Map<String, Object?> app(Object f, List<Object> args) {
    var e = f;
    for (final a in args) {
      e = {'k': 'app', 'f': e, 'a': a};
    }
    return e as Map<String, Object?>;
  }

  Map<String, Object?> bvar(int i) => {'k': 'bvar', 'i': i};
  Map<String, Object?> pi(
    String n,
    Object t,
    Object b, [
    String bi = 'default',
  ]) => {'k': 'pi', 'n': n, 'bi': bi, 't': t, 'b': b};
  const sortU = {
    'k': 'sort',
    'l': {'k': 'param', 'n': 'u'},
  };
  const typeU = {
    'k': 'sort',
    'l': {
      'k': 'succ',
      'l': {'k': 'param', 'n': 'u'},
    },
  };
  const type0 = {'k': 'sort', 'l': one};
  Map<String, Object?> decl(
    String name,
    String kind,
    Object type, {
    List<String> levels = const [],
    Map<String, Object?>? projection,
  }) => {
    'name': name,
    'kind': kind,
    'module': 'Init.Prelude',
    'levelParams': levels,
    'type': type,
    'projection': ?projection,
  };

  final plift = decl(
    'PLift',
    'inductive',
    pi('α', sortU, typeU),
    levels: const ['u'],
  );
  final up = decl(
    'PLift.up',
    'constructor',
    pi(
      'α',
      sortU,
      pi(
        'down',
        bvar(0),
        app(
          c('PLift', [
            {'k': 'param', 'n': 'u'},
          ]),
          [bvar(1)],
        ),
      ),
      'implicit',
    ),
    levels: const ['u'],
  );
  Map<String, Object?> down({bool marked = true}) => decl(
    'PLift.down',
    'definition',
    pi(
      'α',
      sortU,
      pi(
        'self',
        app(
          c('PLift', [
            {'k': 'param', 'n': 'u'},
          ]),
          [bvar(0)],
        ),
        bvar(1),
      ),
      'implicit',
    ),
    levels: const ['u'],
    projection: marked
        ? const {'constructor': 'PLift.up', 'params': 1, 'field': 0}
        : null,
  );
  final nat = decl('Nat', 'inductive', type0);
  final fin = decl('Fin', 'definition', pi('n', c('Nat'), type0));

  // `∀ (n : ℕ) (i : Fin (PLift.down (PLift.up n))) (j : Fin n), i = j`:
  // well typed in Lean, whose `i = j` is at `Fin n` once it reduces.
  Map<String, Object?> theorem() {
    final downUp = app(c('PLift.down', [one]), [
      c('Nat'),
      app(c('PLift.up', [one]), [c('Nat'), bvar(0)]),
    ]);
    return {
      'name': 'Foo.same',
      'kind': 'theorem',
      'module': 'Foo',
      'levelParams': const <String>[],
      'type': pi(
        'n',
        c('Nat'),
        pi(
          'i',
          app(c('Fin'), [downUp]),
          pi(
            'j',
            app(c('Fin'), [bvar(1)]),
            app(c('Eq', [one]), [
              app(c('Fin'), [bvar(2)]),
              bvar(1),
              bvar(0),
            ]),
          ),
        ),
      ),
    };
  }

  ImportedModule convert({bool marked = true}) => LeanToIr(
    LeanExport.fromJson({
      'version': 1,
      'module': 'Foo',
      'declarations': [theorem()],
      'constants': [plift, up, down(marked: marked), nat, fin],
    }),
    module: 'Imported',
  ).convert();

  test('a projection function is an extern projecting its constructor', () {
    final m = convert();
    final d = m.externs.singleWhere((e) => e.leanName == 'PLift.down');
    final ctor = m.externs.singleWhere((e) => e.leanName == 'PLift.up');
    expect(d.projection, IrExternProjection(ctor.ref, 0));
    final outcome = importAndCheck(m);
    expect(outcome.source, contains('projects field 1 of PLiftUp'));
    // Declared after its constructor, which its clause names.
    expect(
      outcome.source.indexOf('extern PLiftUp('),
      lessThan(outcome.source.indexOf('extern PLiftDown(')),
    );
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(outcome.diagnostics.where((d) => d.isError), isEmpty);
  });

  test('dropping the constructor keeps the projection, without its clause', () {
    final m = convert();
    final ctor = m.externs.singleWhere((e) => e.leanName == 'PLift.up');
    final dropped = m.without({ctor.ref.name}, 'dropped');
    final d = dropped.externs.singleWhere((e) => e.leanName == 'PLift.down');
    expect(d.projection, isNull);
    // The theorem, whose statement builds a `PLift.up`, goes with it.
    expect(dropped.theorems, isEmpty);
  });

  test('without the mark, a known Lean projection is one too (offline)', () {
    // A certificate's constants carry no marks: offline verification
    // names its project's projections by Lean name.
    final m = LeanToIr(
      LeanExport.fromJson({
        'version': 1,
        'module': 'Foo',
        'declarations': [theorem()],
        'constants': [plift, up, down(marked: false), nat, fin],
      }),
      module: 'Imported',
      knownLeanProjections: const {
        'PLift.down': (constructor: 'PLift.up', params: 1, field: 0),
      },
    ).convert();
    final d = m.externs.singleWhere((e) => e.leanName == 'PLift.down');
    expect(d.projection, isNotNull);
    expect(importAndCheck(m).mismatches, isEmpty);
  });

  test('without the mark it is opaque, and the statement does not check', () {
    final m = convert(marked: false);
    final d = m.externs.singleWhere((e) => e.leanName == 'PLift.down');
    expect(d.projection, isNull);
    final outcome = importAndCheck(m);
    expect(outcome.diagnostics.where((d) => d.isError), isNotEmpty);
  });

  test('without its constructor in the import it states no clause', () {
    // `PLift.down` used on a variable: `PLift.up` is never mentioned.
    final m = LeanToIr(
      LeanExport.fromJson({
        'version': 1,
        'module': 'Foo',
        'declarations': [
          {
            'name': 'Foo.self',
            'kind': 'theorem',
            'module': 'Foo',
            'levelParams': const <String>[],
            'type': pi(
              'x',
              app(c('PLift', [one]), [c('Nat')]),
              app(c('Eq', [one]), [
                c('Nat'),
                app(c('PLift.down', [one]), [c('Nat'), bvar(0)]),
                app(c('PLift.down', [one]), [c('Nat'), bvar(0)]),
              ]),
            ),
          },
        ],
        'constants': [plift, up, down(), nat, fin],
      }),
      module: 'Imported',
    ).convert();
    expect(m.externs.map((e) => e.leanName), isNot(contains('PLift.up')));
    final d = m.externs.singleWhere((e) => e.leanName == 'PLift.down');
    expect(d.projection, isNull);
    expect(importAndCheck(m).mismatches, isEmpty);
  });
}
