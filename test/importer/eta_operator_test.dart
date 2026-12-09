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

/// An operator constant applied short of its arguments (since 0.93.0) is
/// η-expanded: Lean's `Membership.mem s`, a predicate (`Subtype.coind f
/// h`'s `p`), is `λ a ↦ a ∈ s`, where the importer refused it before
/// ("Membership.mem applied to 4 arguments").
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
  final nat = leanConst('Nat');
  final setNat = app(leanConst('Set', [zero]), [nat]);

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

  // `∀ (s : Set ℕ), @Eq (ℕ → Prop) (Membership.mem s) (Membership.mem s)`.
  Map<String, Object?> memOf(Object s) =>
      app(leanConst('Membership.mem', [zero, zero]), [
        nat,
        setNat,
        app(leanConst('Set.instMembership', [zero]), [nat]),
        s,
      ]);
  final theorem = {
    'name': 'Foo.mem_self',
    'kind': 'theorem',
    'module': 'Foo',
    'levelParams': const <String>[],
    'type': pi(
      's',
      setNat,
      app(leanConst('Eq', [one]), [
        pi('a', nat, prop),
        memOf(bvar(0)),
        memOf(bvar(0)),
      ]),
    ),
  };

  ImportedModule convert(Map<String, Object?> theorem) => LeanToIr(
    LeanExport.fromJson({
      'version': 1,
      'module': 'Foo',
      'declarations': [theorem],
      'constants': [mem],
    }),
    module: 'Imported',
  ).convert();

  test('not short of its instance: the λ would ignore it', () {
    // `@Membership.mem ℕ (Set ℕ) = @Membership.mem ℕ (Set ℕ)`: the
    // instance missing too, which the operator's conversion drops.
    final bare = app(leanConst('Membership.mem', [zero, zero]), [nat, setNat]);
    final m = convert({
      ...theorem,
      'type': app(leanConst('Eq', [one]), [
        pi(
          'i',
          app(leanConst('Membership', [zero, zero]), [nat, setNat]),
          pi('s', setNat, pi('a', nat, prop)),
        ),
        bare,
        bare,
      ]),
    });
    expect(m.theorems, isEmpty);
    expect(m.problems.join(), contains('Membership.mem applied to 2'));
  });

  test('Membership.mem applied short is a predicate λ', () {
    final m = convert(theorem);
    expect(m.theorems, hasLength(1), reason: '${m.problems}');
    expect(
      const IrPrinter().term(m.theorems.single.statement),
      contains('∈ s'),
    );
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(
      outcome.diagnostics.where((d) => d.isError),
      isEmpty,
      reason: outcome.source,
    );
  });
}
