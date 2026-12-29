// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'package:prooflang/src/cli/import_command.dart';
import 'package:prooflang/src/importer/lean_export.dart';
import 'package:prooflang/src/importer/lean_to_ir.dart';
import 'package:test/test.dart';

/// Which instances in scope compete with the one an imported `x ∈ s` is at
/// (since 0.135.0): another `Membership` or `SetLike` at the collection's
/// type, and nothing else. An order there was taken for one, so
/// `SubgroupClass.inclusion_mk` was refused; a second `Membership` was not,
/// as its first argument is the elements' type.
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
  const prop = {'k': 'sort', 'l': zero};
  const type = {'k': 'sort', 'l': one};

  /// The declaration [name] of [type_], a [kind].
  Map<String, Object?> constant(
    String name,
    Object type_, {
    String kind = 'definition',
    bool instance = false,
  }) => {
    'name': name,
    'kind': kind,
    'module': 'Foo.Defs',
    'levelParams': const <String>[],
    'type': type_,
    if (instance) 'instanceReducible': true,
  };

  final constants = [
    // class Membership (α γ : Type), class SetLike (A B : Type),
    // class Foo.C (α : Type), class Foo.D (α : Type)
    constant(
      'Membership',
      pi('α', type, pi('γ', type, type)),
      kind: 'inductive',
    ),
    constant('SetLike', pi('A', type, pi('B', type, type)), kind: 'inductive'),
    constant('Foo.C', pi('α', type, type), kind: 'inductive'),
    constant('Foo.D', pi('α', type, type), kind: 'inductive'),
    // Membership.mem : {α γ : Type} → [Membership α γ] → γ → α → Prop
    constant(
      'Membership.mem',
      pi(
        'α',
        type,
        pi(
          'γ',
          type,
          pi(
            'self',
            app(leanConst('Membership'), [bvar(1), bvar(0)]),
            pi('s', bvar(1), pi('a', bvar(3), prop)),
            'instImplicit',
          ),
          'implicit',
        ),
        'implicit',
      ),
    ),
    // SetLike.instMembership : {A B : Type} → [SetLike A B] → Membership B A
    constant(
      'SetLike.instMembership',
      pi(
        'A',
        type,
        pi(
          'B',
          type,
          pi(
            'i',
            app(leanConst('SetLike'), [bvar(1), bvar(0)]),
            app(leanConst('Membership'), [bvar(1), bvar(2)]),
            'instImplicit',
          ),
          'implicit',
        ),
        'implicit',
      ),
      instance: true,
    ),
    // Subgroup : (G : Type) → [Foo.C G] → Type, and its SetLike instance
    constant(
      'Subgroup',
      pi(
        'G',
        type,
        pi('c', app(leanConst('Foo.C'), [bvar(0)]), type, 'instImplicit'),
      ),
      kind: 'inductive',
    ),
    constant(
      'Subgroup.instSetLike',
      pi(
        'G',
        type,
        pi(
          'c',
          app(leanConst('Foo.C'), [bvar(0)]),
          app(leanConst('SetLike'), [
            app(leanConst('Subgroup'), [bvar(1), bvar(0)]),
            bvar(1),
          ]),
          'instImplicit',
        ),
        'implicit',
      ),
      instance: true,
    ),
  ];

  /// Imports `Foo.t`, stating [statement], with the constants [more] too.
  ImportedModule convert(
    Map<String, Object?> statement, {
    List<Map<String, Object?>> more = const [],
  }) => LeanToIr(
    LeanExport.fromJson({
      'version': 1,
      'module': 'Foo',
      'declarations': [constant('Foo.t', statement, kind: 'theorem')],
      'constants': [...constants, ...more],
    }),
    module: 'Imported',
  ).convert();

  /// `∀ (S G : Type) [i : SetLike S G] [other] (K : S) (x : G), x ∈ K`, at
  /// `SetLike.instMembership`, with [other]'s type under `S`, `G` and `i`.
  ImportedModule beside(Object other) => convert(
    pi(
      'S',
      type,
      pi(
        'G',
        type,
        pi(
          'i',
          app(leanConst('SetLike'), [bvar(1), bvar(0)]),
          pi(
            'other',
            other,
            pi(
              'K',
              bvar(3),
              pi(
                'x',
                bvar(3),
                app(leanConst('Membership.mem'), [
                  bvar(4),
                  bvar(5),
                  app(leanConst('SetLike.instMembership'), [
                    bvar(5),
                    bvar(4),
                    bvar(3),
                  ]),
                  bvar(1),
                  bvar(0),
                ]),
              ),
            ),
            'instImplicit',
          ),
          'instImplicit',
        ),
      ),
    ),
  );

  void expectImported(ImportedModule m) {
    expect(m.theorems, hasLength(1), reason: '${m.problems}');
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(outcome.source, contains('x ∈ '));
  }

  test('an order at the collection type is no competitor', () {
    expectImported(beside(app(leanConst('LE', [zero]), [bvar(2)])));
  });

  test('another SetLike there is one', () {
    final m = beside(app(leanConst('SetLike'), [bvar(2), bvar(1)]));
    expect(m.theorems, isEmpty);
    expect('${m.problems}', contains('two instances may provide it (other'));
  });

  test('and so is a Membership, at its second argument', () {
    final m = beside(app(leanConst('Membership'), [bvar(1), bvar(2)]));
    expect(m.theorems, isEmpty);
    expect('${m.problems}', contains('two instances may provide it (other'));
    // `Membership S G` makes `G` the collection, not `S`.
    expectImported(beside(app(leanConst('Membership'), [bvar(2), bvar(1)])));
  });

  test('a family of them is one only where it may be at the collection', () {
    // `∀ T, Membership G T`, at any type; `∀ T, Membership T G`, at `G`
    // alone, is none at `S`.
    final any = beside(
      pi('T', type, app(leanConst('Membership'), [bvar(2), bvar(0)])),
    );
    expect(any.theorems, isEmpty);
    expect('${any.problems}', contains('two instances may provide it (other'));
    expectImported(
      beside(pi('T', type, app(leanConst('Membership'), [bvar(0), bvar(2)]))),
    );
  });

  test("an instance the collection's own type fixes has no other", () {
    // ∀ (G : Type) [c : C G] [d : D G] (H : @Subgroup G c) (x : G), x ∈ H,
    // whose instance is at `c` because `H`'s type is
    // (`orderOf_eq_card_powers`'s `[Fintype G]` beside its group).
    final group = app(leanConst('Subgroup'), [bvar(4), bvar(3)]);
    final m = convert(
      pi(
        'G',
        type,
        pi(
          'c',
          app(leanConst('Foo.C'), [bvar(0)]),
          pi(
            'd',
            app(leanConst('Foo.D'), [bvar(1)]),
            pi(
              'H',
              app(leanConst('Subgroup'), [bvar(2), bvar(1)]),
              pi(
                'x',
                bvar(3),
                app(leanConst('Membership.mem'), [
                  bvar(4),
                  group,
                  app(leanConst('SetLike.instMembership'), [
                    group,
                    bvar(4),
                    app(leanConst('Subgroup.instSetLike'), [bvar(4), bvar(3)]),
                  ]),
                  bvar(1),
                  bvar(0),
                ]),
              ),
            ),
            'instImplicit',
          ),
          'instImplicit',
        ),
      ),
    );
    expectImported(m);
  });

  test('∪ at a type that is no collection is an extern (0.151.0)', () {
    // `Part α`'s `a ∪ b`: ∀ (a b : Foo.P), a ∪ b = a ∪ b.
    final carrier = leanConst('Foo.P');
    final union = app(leanConst('Union.union', [zero]), [
      carrier,
      leanConst('Foo.P.instUnion'),
      bvar(1),
      bvar(0),
    ]);
    final m = convert(
      pi(
        'a',
        carrier,
        pi('b', carrier, app(leanConst('Eq', [one]), [carrier, union, union])),
      ),
      more: [
        constant('Foo.P', type, kind: 'inductive'),
        constant('Union', pi('α', type, type), kind: 'inductive'),
        constant(
          'Union.union',
          pi(
            'α',
            type,
            pi(
              'self',
              app(leanConst('Union'), [bvar(0)]),
              pi('a', bvar(1), pi('b', bvar(2), bvar(3))),
              'instImplicit',
            ),
            'implicit',
          ),
        ),
        constant(
          'Foo.P.instUnion',
          app(leanConst('Union'), [carrier]),
          instance: true,
        ),
      ],
    );
    expect(m.theorems, hasLength(1), reason: '${m.problems}');
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(outcome.source, contains('UnionUnion(a, b) = UnionUnion(a, b)'));
    expect(outcome.source, isNot(contains('∪')));
  });

  test("a cofinal set's own Membership is known by name (0.143.0)", () {
    // ∀ (P : Type) [c : C P] [d : D P] (S : @Collection P c) (x : P), x ∈ S,
    // at an instance the export does not say is registered, as no
    // certificate does. Only Mathlib's own is known to have no other.
    ImportedModule ofCollection(String collection) {
      final parameters = pi(
        'P',
        type,
        pi('c', app(leanConst('Foo.C'), [bvar(0)]), type, 'instImplicit'),
      );
      final membership = pi(
        'P',
        type,
        pi(
          'c',
          app(leanConst('Foo.C'), [bvar(0)]),
          app(leanConst('Membership'), [
            bvar(1),
            app(leanConst(collection), [bvar(1), bvar(0)]),
          ]),
          'instImplicit',
        ),
        'implicit',
      );
      final instance = '$collection.instMembership';
      final statement = pi(
        'P',
        type,
        pi(
          'c',
          app(leanConst('Foo.C'), [bvar(0)]),
          pi(
            'd',
            app(leanConst('Foo.D'), [bvar(1)]),
            pi(
              'S',
              app(leanConst(collection), [bvar(2), bvar(1)]),
              pi(
                'x',
                bvar(3),
                app(leanConst('Membership.mem'), [
                  bvar(4),
                  app(leanConst(collection), [bvar(4), bvar(3)]),
                  app(leanConst(instance), [bvar(4), bvar(3)]),
                  bvar(1),
                  bvar(0),
                ]),
              ),
            ),
            'instImplicit',
          ),
          'instImplicit',
        ),
      );
      return convert(
        statement,
        more: [
          constant(collection, parameters, kind: 'inductive'),
          constant(instance, membership),
        ],
      );
    }

    expectImported(ofCollection('Order.Cofinal'));
    expect(ofCollection('Foo.Cofinal').theorems, isEmpty);
  });
}
