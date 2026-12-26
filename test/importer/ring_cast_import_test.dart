// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'package:prooflang/src/cli/import_command.dart';
import 'package:prooflang/src/importer/lean_export.dart';
import 'package:prooflang/src/importer/lean_to_ir.dart';
import 'package:test/test.dart';

/// Lean's `↑n` at a ring, imported as `(n: R)`, and a product of three types
/// (a matrix product's), which ProofLang's `*` is not (since 0.136.0).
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
  const type = {'k': 'sort', 'l': one};
  final nat = leanConst('Nat');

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
    // class NatCast (R : Type), and a ring's.
    constant('NatCast', pi('R', type, type), kind: 'inductive'),
    constant(
      'Foo.ringNatCast',
      pi(
        'R',
        type,
        pi(
          'i',
          app(leanConst('Ring', [zero]), [bvar(0)]),
          app(leanConst('NatCast'), [bvar(1)]),
          'instImplicit',
        ),
        'implicit',
      ),
      instance: true,
    ),
    // class Lattice, and a linear order's; a ring's additive group; `abs`.
    constant('Lattice', pi('α', type, type), kind: 'inductive'),
    for (final (name, from, to) in [
      ('Foo.orderLattice', leanConst('LinearOrder', [zero]), 'Lattice'),
      ('Foo.ringGroup', leanConst('Ring', [zero]), 'AddGroup'),
    ])
      constant(
        name,
        pi(
          'α',
          type,
          pi(
            'i',
            app(from, [bvar(0)]),
            app(leanConst(to, [if (to == 'AddGroup') zero]), [bvar(1)]),
            'instImplicit',
          ),
          'implicit',
        ),
        instance: true,
      ),
    constant(
      'abs',
      pi(
        'α',
        type,
        pi(
          'l',
          app(leanConst('Lattice'), [bvar(0)]),
          pi(
            'g',
            app(leanConst('AddGroup', [zero]), [bvar(1)]),
            pi('a', bvar(2), bvar(3)),
            'instImplicit',
          ),
          'instImplicit',
        ),
        'implicit',
      ),
    ),
    // class HMul (A B C : Type), HMul.hMul : [HMul A B C] → A → B → C
    constant(
      'HMul',
      pi('A', type, pi('B', type, pi('C', type, type))),
      kind: 'inductive',
    ),
    constant(
      'HMul.hMul',
      pi(
        'A',
        type,
        pi(
          'B',
          type,
          pi(
            'C',
            type,
            pi(
              'self',
              app(leanConst('HMul'), [bvar(2), bvar(1), bvar(0)]),
              pi('a', bvar(3), pi('b', bvar(3), bvar(3))),
              'instImplicit',
            ),
            'implicit',
          ),
          'implicit',
        ),
        'implicit',
      ),
    ),
  ];

  /// Imports `Foo.t`, stating [statement].
  ImportedModule convert(Map<String, Object?> statement) => LeanToIr(
    LeanExport.fromJson({
      'version': 1,
      'module': 'Foo',
      'declarations': [constant('Foo.t', statement, kind: 'theorem')],
      'constants': constants,
    }),
    module: 'Imported',
  ).convert();

  /// The source of [m]'s one theorem, which must read back as it is.
  String sourceOf(ImportedModule m) {
    expect(m.theorems, hasLength(1), reason: '${m.problems}');
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    return outcome.source;
  }

  /// `∀ (R : Type) [i : Ring R] (n : ℕ) (x : R), ↑cast = x`, with [cast]
  /// under these four.
  ImportedModule castOf(Object cast) => convert(
    pi(
      'R',
      type,
      pi(
        'i',
        app(leanConst('Ring', [zero]), [bvar(0)]),
        pi(
          'n',
          nat,
          pi(
            'x',
            bvar(2),
            app(leanConst('Eq', [one]), [
              bvar(3),
              app(leanConst('Nat.cast', [zero]), [
                bvar(3),
                app(leanConst('Foo.ringNatCast'), [bvar(3), bvar(2)]),
                cast,
              ]),
              bvar(0),
            ]),
          ),
        ),
        'instImplicit',
      ),
    ),
  );

  test('a cast of a variable to a ring', () {
    expect(sourceOf(castOf(bvar(1))), contains('(n: R) = x'));
  });

  test('a cast of a numeral, stated at ℕ', () {
    final three = app(leanConst('OfNat.ofNat', [zero]), [
      nat,
      {'k': 'nat', 'v': '3'},
      app(leanConst('instOfNatNat'), [
        {'k': 'nat', 'v': '3'},
      ]),
    ]);
    expect(sourceOf(castOf(three)), contains('((3: ℕ): R) = x'));
  });

  /// `∀ (R : Type) [i : Ring R] [o : LinearOrder R] [e : extra R] (x : R),
  /// |x| = x`, at `i`'s group and `o`'s lattice.
  ImportedModule absolute(Object extra) => convert(
    pi(
      'R',
      type,
      pi(
        'i',
        app(leanConst('Ring', [zero]), [bvar(0)]),
        pi(
          'o',
          app(leanConst('LinearOrder', [zero]), [bvar(1)]),
          pi(
            'e',
            app(extra, [bvar(2)]),
            pi(
              'x',
              bvar(3),
              app(leanConst('Eq', [one]), [
                bvar(4),
                app(leanConst('abs'), [
                  bvar(4),
                  app(leanConst('Foo.orderLattice'), [bvar(4), bvar(2)]),
                  app(leanConst('Foo.ringGroup'), [bvar(4), bvar(3)]),
                  bvar(0),
                ]),
                bvar(0),
              ]),
            ),
            'instImplicit',
          ),
          'instImplicit',
        ),
        'instImplicit',
      ),
    ),
  );

  test('an absolute value at a ring and an order, which are no rivals', () {
    expect(
      sourceOf(absolute(leanConst('Monoid', [zero]))),
      contains('|x| = x'),
    );
  });

  test('…and beside a second lattice or a second group, stated at both of '
      'its own (since 0.141.0)', () {
    // The instance with the rival names the binder it is built on; the other,
    // which search finds, only its type where its own text would not tell it.
    for (final (rival, stated) in [
      (leanConst('Lattice'), 'FooOrderLattice{o}, FooRingGroup{i}'),
      (
        leanConst('LinearOrder', [zero]),
        'FooOrderLattice{o}, (FooRingGroup: AddGroup(R))',
      ),
      (
        leanConst('AddGroup', [zero]),
        '(FooOrderLattice: Lattice(R)), FooRingGroup{i}',
      ),
    ]) {
      final source = sourceOf(absolute(rival));
      expect(source, contains('abs{$stated}(x) = x'));
      expect(source, isNot(contains('|x|')));
    }
  });

  /// `∀ (A B C : Type) [i : HMul A B C] (a : A) (b : B) (c : C), a * b = c`.
  ImportedModule product() => convert(
    pi(
      'A',
      type,
      pi(
        'B',
        type,
        pi(
          'C',
          type,
          pi(
            'i',
            app(leanConst('HMul'), [bvar(2), bvar(1), bvar(0)]),
            pi(
              'a',
              bvar(3),
              pi(
                'b',
                bvar(3),
                pi(
                  'c',
                  bvar(3),
                  app(leanConst('Eq', [one]), [
                    bvar(4),
                    app(leanConst('HMul.hMul'), [
                      bvar(6),
                      bvar(5),
                      bvar(4),
                      bvar(3),
                      bvar(2),
                      bvar(1),
                    ]),
                    bvar(0),
                  ]),
                ),
              ),
            ),
            'instImplicit',
          ),
        ),
      ),
    ),
  );

  test('a product of three types is Lean\'s own constant, not `*`', () {
    final source = sourceOf(product());
    expect(source, contains('(HMulHMul(a, b): C) = c'));
    expect(source, isNot(contains('a * b')));
  });
}
