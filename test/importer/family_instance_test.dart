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

/// An instance at a type family applied to bound variables (since 0.96.0):
/// `x ∈ t` at `Set.instMembership (β i)` is the instance search finds at
/// that type, so the importer drops it as at any other carrier, where it
/// refused it before ("an instance built from the arguments", the index
/// `i` a value). An index that is computed (`β (g i)`) is still refused:
/// the re-elaboration would have to solve `β` by higher-order unification
/// (`Equiv.sigmaCongrLeft_apply`'s `β (⇑e a)`).
void main() {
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
  const prop = {'k': 'sort', 'l': zero};
  const type = {'k': 'sort', 'l': one};

  // `Membership.mem : {α : Type u} → {γ : Type v} → [Membership α γ] → γ →
  // α → Prop`, the collection before the element (Lean 4).
  final mem = {
    'name': 'Membership.mem',
    'kind': 'definition',
    'module': 'Init.Prelude',
    'levelParams': const ['u', 'v'],
    'type': pi(
      'α',
      const {
        'k': 'sort',
        'l': {'k': 'succ', 'l': u},
      },
      pi(
        'γ',
        const {
          'k': 'sort',
          'l': {'k': 'succ', 'l': v},
        },
        pi(
          'self',
          app(leanConst('Membership', [u, v]), [bvar(1), bvar(0)]),
          pi('coll', bvar(1), pi('a', bvar(3), prop)),
          'instImplicit',
        ),
        'implicit',
      ),
      'implicit',
    ),
  };

  /// `∀ (ι : Type) (β : ι → Type) (g : ι → ι) (i : ι) (x : β k) (t : Set
  /// (β k)), (x ∈ t) = (x ∈ t)`, where the index `k` is `i`, or `g i` when
  /// [computed].
  Map<String, Object?> theorem({required bool computed}) {
    // β applied to the index, with β, g and i at de Bruijn indices [b],
    // [g] and [i] where it occurs.
    Object family(int b, int g, int i) => app(bvar(b), [
      computed ? app(bvar(g), [bvar(i)]) : bvar(i),
    ]);
    // Under ι β g i x t: ι 5, β 4, g 3, i 2, x 1, t 0.
    final carrier = family(4, 3, 2);
    final member = app(leanConst('Membership.mem', [zero, zero]), [
      carrier,
      app(leanConst('Set', [zero]), [carrier]),
      app(leanConst('Set.instMembership', [zero]), [carrier]),
      bvar(0),
      bvar(1),
    ]);
    return {
      'name': 'Foo.mem_family',
      'kind': 'theorem',
      'module': 'Foo',
      'levelParams': const <String>[],
      'type': pi(
        'ι',
        type,
        pi(
          'β',
          pi('_', bvar(0), type),
          pi(
            'g',
            pi('_', bvar(1), bvar(2)),
            pi(
              'i',
              bvar(2),
              pi(
                'x',
                family(2, 1, 0),
                pi(
                  't',
                  app(leanConst('Set', [zero]), [family(3, 2, 1)]),
                  app(leanConst('Eq', [one]), [prop, member, member]),
                ),
              ),
            ),
          ),
        ),
      ),
    };
  }

  ImportedModule convert(Map<String, Object?> theorem) => LeanToIr(
    LeanExport.fromJson({
      'version': 1,
      'module': 'Foo',
      'declarations': [theorem],
      'constants': [mem],
    }),
    module: 'Imported',
  ).convert();

  test('`∈` at a family applied to a bound variable imports', () {
    final m = convert(theorem(computed: false));
    expect(m.theorems, hasLength(1), reason: '${m.problems}');
    expect(
      const IrPrinter().term(m.theorems.single.statement),
      contains('x ∈ t'),
    );
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(
      outcome.diagnostics.where((d) => d.isError),
      isEmpty,
      reason: outcome.source,
    );
  });

  test('`∈` at a family applied to a computed index is refused', () {
    final m = convert(theorem(computed: true));
    expect(m.theorems, isEmpty);
    expect(m.problems.join(), contains('built from the arguments'));
  });
}
