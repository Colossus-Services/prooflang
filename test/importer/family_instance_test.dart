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

  // `class Membership (α : outParam (Type u)) (γ : Type v)`, the class of
  // the competing instance family (its result sort simplified to `Type`).
  final membership = {
    'name': 'Membership',
    'kind': 'inductive',
    'module': 'Init.Prelude',
    'levelParams': const ['u', 'v'],
    'type': pi(
      'α',
      const {
        'k': 'sort',
        'l': {'k': 'succ', 'l': u},
      },
      pi('γ', const {
        'k': 'sort',
        'l': {'k': 'succ', 'l': v},
      }, type),
    ),
  };

  /// `∀ (ι : Type) (β : ι → Type) (g : ι → ι) (i : ι) (x : β k) (t : Set
  /// (β k)), (x ∈ t) = (x ∈ t)`, where the index `k` is `i`, or `g i` when
  /// [computed]. With [letBound], the instance reaches `i` through a `let`
  /// of the term (`let k := g i; Set.instMembership (β k)`). With
  /// [competingFamily], an unused `[inst : ∀ j, Membership (β j) (Set (β
  /// j))]` follows `t`, so the statement sits under 7 binders.
  Map<String, Object?> theorem({
    bool computed = false,
    bool letBound = false,
    bool competingFamily = false,
  }) {
    // β applied to the index, with β, g and i at de Bruijn indices [b],
    // [g] and [i] where it occurs.
    Object family(int b, int g, int i) => app(bvar(b), [
      computed ? app(bvar(g), [bvar(i)]) : bvar(i),
    ]);
    // Under ι β g i x t (and inst): ι 5, β 4, g 3, i 2, x 1, t 0, each
    // shifted by `o` under `inst`.
    final o = competingFamily ? 1 : 0;
    final carrier = family(4 + o, 3 + o, 2 + o);
    // `let k : ι := g i; Set.instMembership (β k)`: under the let, β is one
    // further out and `k` is 0.
    final instance = letBound
        ? {
            'k': 'let',
            'n': 'k',
            't': bvar(5 + o),
            'v': app(bvar(3 + o), [bvar(2 + o)]),
            'b': app(leanConst('Set.instMembership', [zero]), [
              app(bvar(5 + o), [bvar(0)]),
            ]),
          }
        : app(leanConst('Set.instMembership', [zero]), [carrier]);
    final member = app(leanConst('Membership.mem', [zero, zero]), [
      carrier,
      app(leanConst('Set', [zero]), [carrier]),
      instance,
      bvar(0 + o),
      bvar(1 + o),
    ]);
    final statement = app(leanConst('Eq', [one]), [prop, member, member]);
    // `∀ j : ι, Membership (β j) (Set (β j))` under ι β g i x t.
    Object betaJ() => app(bvar(5), [bvar(0)]);
    final body = competingFamily
        ? pi(
            'inst',
            pi(
              'j',
              bvar(5),
              app(leanConst('Membership', [zero, zero]), [
                betaJ(),
                app(leanConst('Set', [zero]), [betaJ()]),
              ]),
            ),
            statement,
            'instImplicit',
          )
        : statement;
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
                pi('t', app(leanConst('Set', [zero]), [family(3, 2, 1)]), body),
              ),
            ),
          ),
        ),
      ),
    };
  }

  /// Imports the one declaration [theorem] of module `Foo` into module
  /// `Imported`, with the hand-built `Membership.mem` ([mem]) and
  /// `Membership` ([membership]) as the constants the export describes
  /// (`Set`, `Set.instMembership` and `Eq` are the prelude's). Every test
  /// converts through it.
  ImportedModule convert(Map<String, Object?> theorem) => LeanToIr(
    LeanExport.fromJson({
      'version': 1,
      'module': 'Foo',
      'declarations': [theorem],
      'constants': [mem, membership],
    }),
    module: 'Imported',
  ).convert();

  test('`∈` at a family applied to a bound variable imports', () {
    final m = convert(theorem());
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

  test('`∈` at a family applied to a let-bound index is refused', () {
    // `let k := g i; Set.instMembership (β k)`: `k` is a bound variable,
    // but of the term, and its value is computed. The let's value alone
    // refuses it (`g i` is built from the arguments); the family rule asks
    // for the declaration's variables besides, so `β k` is never taken as
    // `β i`.
    final m = convert(theorem(letBound: true));
    expect(m.theorems, isEmpty);
    expect(m.problems.join(), contains('built from the arguments'));
  });

  test('`∈` at a family applied, with an unused instance family in scope, '
      'is refused', () {
    // `[inst : ∀ j, Membership (β j) (Set (β j))]`: search may take `inst
    // i` for `x ∈ t`, not `Set.instMembership (β i)`.
    final m = convert(theorem(competingFamily: true));
    expect(m.theorems, isEmpty);
    expect(m.problems.join(), contains('two instances may provide it (inst'));
  });
}
