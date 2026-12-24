// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'package:prooflang/src/cli/import_command.dart';
import 'package:prooflang/src/importer/lean_export.dart';
import 'package:prooflang/src/importer/lean_to_ir.dart';
import 'package:test/test.dart';

/// An arithmetic operator at an instance Lean's search may miss, stated with
/// its Lean constant (since 0.139.0): `HMulHMul{instHMul{…}}(a, b)`.
void main() {
  /// The Lean constant [name] applied to [args].
  Map<String, Object?> app(String name, [List<Object> args = const []]) {
    Object e = {'k': 'const', 'n': name, 'ls': const <Object>[]};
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

  /// A constant of [kind] named [name] with Lean type [type]; with
  /// [unregistered], a definition of an instance that is not declared one.
  Map<String, Object?> decl(
    String name,
    String kind,
    Object type, {
    bool unregistered = false,
  }) => {
    'name': name,
    'kind': kind,
    'module': 'Foo',
    'levelParams': const <String>[],
    'type': type,
    if (unregistered) 'unregisteredInstance': true,
  };

  /// A class of one type, `[name] : Type → Type`.
  Map<String, Object?> classOf(String name) =>
      decl(name, 'inductive', pis([('α', type, explicit)], type));

  /// A definition giving [result] of `α` from `[i : given α]`.
  Map<String, Object?> instanceOf(
    String name,
    String given,
    Map<String, Object?> result, {
    bool unregistered = false,
  }) => decl(
    name,
    'definition',
    pis([
      ('α', type, implicit),
      ('i', app(given, [bvar(0)]), instance),
    ], result),
    unregistered: unregistered,
  );

  /// A class of an operator, `[name] : Type → Type → outParam Type → Type`.
  Map<String, Object?> operatorClass(String name) => decl(
    name,
    'inductive',
    pis([
      ('α', type, explicit),
      ('β', type, explicit),
      ('γ', app('outParam', [type]), explicit),
    ], type),
  );

  /// The operator [name] of the class [cls]: `{α β : Type} {γ : outParam
  /// Type} [cls α β γ] (a : α) (b : β) : γ`.
  Map<String, Object?> operator(String name, String cls) => decl(
    name,
    'definition',
    pis([
      ('α', type, implicit),
      ('β', type, implicit),
      ('γ', app('outParam', [type]), implicit),
      ('self', app(cls, [bvar(2), bvar(1), bvar(0)]), instance),
      ('a', bvar(3), explicit),
      ('b', bvar(3), explicit),
    ], bvar(3)),
  );

  final constants = [
    classOf('Group'),
    classOf('Mul'),
    classOf('Inv'),
    operatorClass('HMul'),
    operatorClass('HPow'),
    // class Pow (α β : Type).
    decl(
      'Pow',
      'inductive',
      pis([('α', type, explicit), ('β', type, explicit)], type),
    ),
    decl('Nat', 'inductive', type),
    operator('HMul.hMul', 'HMul'),
    operator('HPow.hPow', 'HPow'),
    // Inv.inv {α : Type} [Inv α] (a : α) : α.
    decl(
      'Inv.inv',
      'definition',
      pis([
        ('α', type, implicit),
        ('self', app('Inv', [bvar(0)]), instance),
        ('a', bvar(1), explicit),
      ], bvar(2)),
    ),
    instanceOf('instHMul', 'Mul', app('HMul', [bvar(1), bvar(1), bvar(1)])),
    // instHPow {α β : Type} [Pow α β] : HPow α β α.
    decl(
      'instHPow',
      'definition',
      pis([
        ('α', type, implicit),
        ('β', type, implicit),
        ('i', app('Pow', [bvar(1), bvar(0)]), instance),
      ], app('HPow', [bvar(2), bvar(1), bvar(2)])),
    ),
    instanceOf('Foo.groupMul', 'Group', app('Mul', [bvar(1)])),
    instanceOf('Foo.groupInv', 'Group', app('Inv', [bvar(1)])),
    instanceOf('Foo.groupPow', 'Group', app('Pow', [bvar(1), app('Nat')])),
    // As Mathlib's `Set.mul`, an instance only in a scope.
    instanceOf(
      'Foo.scopedMul',
      'Group',
      app('Mul', [bvar(1)]),
      unregistered: true,
    ),
  ];

  /// The source of `∀ (G : Type) (g₁ [g₂] : Group G) (a : G) (n : ℕ), s₁ =
  /// s₂`, imported and read back alike: each side is [side] at `G`, the group
  /// there (`g₁`, then `g₂` when [twoGroups]), `a` and `n`.
  String sourceOf(
    Map<String, Object?> Function(Object g, Object group, Object a, Object n)
    side, {
    bool twoGroups = true,
  }) {
    final groups = twoGroups ? 2 : 1;
    final g = bvar(2 + groups);
    Map<String, Object?> at(int group) =>
        side(g, bvar(group), bvar(1), bvar(0));
    final m = LeanToIr(
      LeanExport.fromJson({
        'version': 1,
        'module': 'Foo',
        'declarations': [
          decl(
            'Foo.t',
            'theorem',
            pis([
              ('G', type, explicit),
              ('g₁', app('Group', [bvar(0)]), instance),
              if (twoGroups) ('g₂', app('Group', [bvar(1)]), instance),
              ('a', bvar(groups), explicit),
              ('n', app('Nat'), explicit),
            ], app('Eq', [g, at(1 + groups), at(2)])),
          ),
        ],
        'constants': constants,
      }),
      module: 'Imported',
    ).convert();
    expect(m.problems, isEmpty);
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    return outcome.source;
  }

  /// `a * a` at the `Mul` that [mul] gives of the group.
  Map<String, Object?> Function(Object, Object, Object, Object) product(
    String mul,
  ) =>
      (g, group, a, n) => app('HMul.hMul', [
        g,
        g,
        g,
        app('instHMul', [
          g,
          app(mul, [g, group]),
        ]),
        a,
        a,
      ]);

  test('a product at an instance that is not registered', () {
    final source = sourceOf(product('Foo.scopedMul'), twoGroups: false);
    // Its `Group(G)`, the only one, is left to search.
    expect(
      source,
      contains('HMulHMul{instHMul{(FooScopedMul: Mul(G))}}(a, a)'),
    );
  });

  test('a product at the instance search finds stays `*`', () {
    final source = sourceOf(product('Foo.groupMul'), twoGroups: false);
    expect(source, contains('a * a = a * a'));
  });

  group('beside a second group, each side says which it is at', () {
    // Stating `instHMul` alone would leave its `Mul(G)` to search, and both
    // sides would read alike.
    test('a product', () {
      final source = sourceOf(product('Foo.groupMul'));
      expect(source, contains('instHMul{FooGroupMul{g₁}}'));
      expect(source, contains('instHMul{FooGroupMul{g₂}}'));
    });

    test('a power, whose class takes the exponent too', () {
      final source = sourceOf(
        (g, group, a, n) => app('HPow.hPow', [
          g,
          app('Nat'),
          g,
          app('instHPow', [
            g,
            app('Nat'),
            app('Foo.groupPow', [g, group]),
          ]),
          a,
          n,
        ]),
      );
      expect(source, contains('instHPow{FooGroupPow{g₁}}'));
      expect(source, contains('instHPow{FooGroupPow{g₂}}'));
    });

    test('an inverse, a function of the prelude', () {
      final source = sourceOf(
        (g, group, a, n) => app('Inv.inv', [
          g,
          app('Foo.groupInv', [g, group]),
          a,
        ]),
      );
      expect(source, contains('InvInv{FooGroupInv{g₁}}(a)'));
      expect(source, contains('InvInv{FooGroupInv{g₂}}(a)'));
    });
  });
}
