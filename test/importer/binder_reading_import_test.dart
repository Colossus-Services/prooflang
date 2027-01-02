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

/// Two binders an import read as another kind than the checker does (since
/// 0.162.0), so that the statement came back with another meaning and was
/// refused: the premise of an arrow between propositions that only a
/// definition's value shows are ones, and an instance that `∃` binds.
void main() {
  Map<String, Object?> leanConst(
    String name, [
    List<Object> levels = const [],
  ]) => {'k': 'const', 'n': name, 'ls': levels};

  Map<String, Object?> app(Object fn, List<Object> args) {
    var e = fn;
    for (final a in args) {
      e = {'k': 'app', 'f': e, 'a': a};
    }
    return e as Map<String, Object?>;
  }

  Map<String, Object?> bvar(int index) => {'k': 'bvar', 'i': index};

  Map<String, Object?> binder(
    String kind,
    String name,
    Object domain,
    Object body, [
    String info = 'default',
  ]) => {'k': kind, 'n': name, 'bi': info, 't': domain, 'b': body};

  Map<String, Object?> pi(
    String name,
    Object domain,
    Object body, [
    String info = 'default',
  ]) => binder('pi', name, domain, body, info);

  const zero = {'k': 'zero'};
  const one = {'k': 'succ', 'l': zero};
  const prop = {'k': 'sort', 'l': zero};
  const type = {'k': 'sort', 'l': one};

  Map<String, Object?> constant(
    String name,
    Object type, {
    Object? value,
    String kind = 'definition',
  }) => {
    'name': name,
    'kind': kind,
    'module': 'Foo',
    'levelParams': const <String>[],
    'type': type,
    'value': ?value,
  };

  /// The theorem `Bar.t` of [statement], imported and read back.
  ImportOutcome imported(
    Object statement,
    List<Map<String, Object?>> constants,
  ) {
    final module = LeanToIr(
      LeanExport.fromJson({
        'version': 1,
        'module': 'Bar',
        'declarations': [
          {...constant('Bar.t', statement, kind: 'theorem'), 'module': 'Bar'},
        ],
        'constants': constants,
      }),
      module: 'Imported',
    ).convert();
    expect(module.problems, isEmpty);
    return importAndCheck(module);
  }

  test('an arrow between propositions a definition hides', () {
    // def Property (α : Type) : Type := α → Prop
    final property = constant(
      'Foo.Property',
      pi('α', type, type),
      value: binder('lam', 'α', type, pi('a', bvar(0), prop)),
    );
    // ∀ (α : Type) (P : Property α) (a : α), ((∀ x : α, P x) → P a) ∧ True
    final outcome = imported(
      pi(
        'α',
        type,
        pi(
          'P',
          app(leanConst('Foo.Property'), [bvar(0)]),
          pi(
            'a',
            bvar(1),
            app(leanConst('And'), [
              pi(
                'h',
                pi('x', bvar(2), app(bvar(2), [bvar(0)])),
                app(bvar(2), [bvar(1)]),
              ),
              leanConst('True'),
            ]),
          ),
        ),
      ),
      [property],
    );
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(outcome.ok, isTrue, reason: outcome.source);
    final statement = outcome.imported.theorems.single.statement;
    expect(((statement as IrBinary).left as IrBinary).op, IrBinaryOp.implies);
  });

  test('an instance that ∃ binds', () {
    // class Marked (α : Type) : Type
    final marked = {
      ...constant('Foo.Marked', pi('α', type, type), kind: 'inductive'),
      'class': true,
    };
    // def holds (α : Type) [Marked α] : Prop
    final holds = constant(
      'Foo.holds',
      pi(
        'α',
        type,
        pi(
          'inst',
          app(leanConst('Foo.Marked'), [bvar(0)]),
          prop,
          'instImplicit',
        ),
      ),
    );
    // ∀ (α : Type), ∃ (m : Marked α), @holds α m
    final outcome = imported(
      pi(
        'α',
        type,
        app(leanConst('Exists', [one]), [
          app(leanConst('Foo.Marked'), [bvar(0)]),
          binder(
            'lam',
            'm',
            app(leanConst('Foo.Marked'), [bvar(0)]),
            app(leanConst('Foo.holds'), [bvar(1), bvar(0)]),
          ),
        ]),
      ),
      [marked, holds],
    );
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(outcome.ok, isTrue, reason: outcome.source);
    final exists = outcome.imported.theorems.single.statement as IrQuant;
    expect(exists.binder.info, BinderInfo.instance);
  });
}
