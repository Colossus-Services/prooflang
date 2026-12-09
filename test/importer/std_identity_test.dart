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

/// An extern for a Lean constant a prelude entry stands for, at the
/// entry's type, *is* that entry (since 0.90.0 the importer agrees with the
/// elaborator, `Prelude.identityOfExtern`): `Set.image` applied short
/// (`Injective (Set.image f)`) is declared as an extern `SetImage`, which
/// the elaborator gives `std:setImage`'s identity, so the importer must
/// hash it so too, or the self-check refuses what mentions it.
void main() {
  test('the shared rule: Set.image at its type is setImage', () {
    expect(
      Prelude.identityOfExtern('Set.image', Prelude.setImage.type),
      'std:setImage',
    );
    expect(Prelude.identityOfExtern('Set.image', Prelude.set.type), isNull);
    expect(
      Prelude.identityOfExtern('Foo.image', Prelude.setImage.type),
      isNull,
    );
  });

  // `∀ (f : ℕ → ℕ), Set.image f = Set.image f`, in the exporter's format:
  // `Set.image` applied to its function alone.
  /// A Lean constant node, [name] at universe [levels].
  Map<String, Object?> leanConst(
    String name, [
    List<Object> levels = const [],
  ]) => {'k': 'const', 'n': name, 'ls': levels};

  /// [fn] applied to [args], one `app` node per argument.
  Map<String, Object?> app(Object fn, List<Object> args) {
    var e = fn;
    for (final a in args) {
      e = {'k': 'app', 'f': e, 'a': a};
    }
    return e as Map<String, Object?>;
  }

  /// The de Bruijn variable [index].
  Map<String, Object?> bvar(int index) => {'k': 'bvar', 'i': index};

  /// `(name : domain) → body`, with Lean's binder info [info].
  Map<String, Object?> pi(
    String name,
    Object domain,
    Object body, [
    String info = 'default',
  ]) => {'k': 'pi', 'n': name, 'bi': info, 't': domain, 'b': body};
  const zero = {'k': 'zero'};
  const one = {'k': 'succ', 'l': zero};
  const u = {'k': 'param', 'n': 'u'};
  const v = {'k': 'param', 'n': 'v'};
  final nat = leanConst('Nat');

  /// `Set.{level} element`.
  Map<String, Object?> setOf(Object element, Object level) =>
      app(leanConst('Set', [level]), [element]);

  final setImage = {
    'name': 'Set.image',
    'kind': 'definition',
    'module': 'Mathlib.Data.Set.Defs',
    'levelParams': const ['u', 'v'],
    'type': pi(
      'α',
      const {
        'k': 'sort',
        'l': {'k': 'succ', 'l': u},
      },
      pi(
        'β',
        const {
          'k': 'sort',
          'l': {'k': 'succ', 'l': v},
        },
        pi(
          'f',
          pi('a', bvar(1), bvar(1)),
          pi('s', setOf(bvar(2), u), setOf(bvar(2), v)),
        ),
        'implicit',
      ),
      'implicit',
    ),
  };
  final theorem = {
    'name': 'Foo.image_injective',
    'kind': 'theorem',
    'module': 'Foo',
    'levelParams': const <String>[],
    'type': pi(
      'f',
      pi('a', nat, nat),
      app(leanConst('Eq', [one]), [
        pi('s', setOf(nat, zero), setOf(nat, zero)),
        app(leanConst('Set.image', [zero, zero]), [nat, nat, bvar(0)]),
        app(leanConst('Set.image', [zero, zero]), [nat, nat, bvar(0)]),
      ]),
    ),
  };

  test('the importer hashes such an extern as the entry', () {
    final m = LeanToIr(
      LeanExport.fromJson({
        'version': 1,
        'module': 'Foo',
        'declarations': [theorem],
        'constants': [setImage],
      }),
      module: 'Imported',
    ).convert();
    expect(m.theorems, hasLength(1), reason: '${m.problems}');
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(
      outcome.diagnostics.where((d) => d.isError),
      isEmpty,
      reason: outcome.source,
    );
  });
}
