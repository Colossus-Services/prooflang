// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'package:prooflang/prooflang.dart';
import 'package:prooflang/src/cli/import_command.dart';
import 'package:prooflang/src/importer/ir_to_prooflang.dart';
import 'package:prooflang/src/importer/lean_export.dart';
import 'package:prooflang/src/importer/lean_to_ir.dart';
import 'package:test/test.dart';

/// What importing Mathlib's definitions by cases needs of the importer (since
/// 0.150.0): their `match`es as the `casesOn` the checker reduces, the kind of
/// a parameter whose type is a proposition only once a definition unfolds, an
/// abbreviation of a class as a class, and relations of numerals alone.
void main() {
  // Hand-written exports, in the exporter's format.
  const zero = {'k': 'zero'};
  const one = {'k': 'succ', 'l': zero};
  const prop = {'k': 'sort', 'l': zero};
  const type = {'k': 'sort', 'l': one};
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

  Map<String, Object?> bvar(int i) => {'k': 'bvar', 'i': i};
  Map<String, Object?> pi(
    String name,
    Object domain,
    Object body, [
    String info = 'default',
  ]) => {'k': 'pi', 'n': name, 'bi': info, 't': domain, 'b': body};
  Map<String, Object?> lam(String name, Object domain, Object body) => {
    'k': 'lam',
    'n': name,
    'bi': 'default',
    't': domain,
    'b': body,
  };
  Map<String, Object?> decl(
    String name,
    String kind,
    Object type, {
    Object? value,
    bool reducible = false,
  }) => {
    'name': name,
    'kind': kind,
    'module': 'Foo',
    'levelParams': const <String>[],
    'type': type,
    'value': ?value,
    if (reducible) 'reducible': true,
  };

  final nat = leanConst('Nat');
  Map<String, Object?> numeral(int value) =>
      app(leanConst('OfNat.ofNat', [zero]), [
        nat,
        {'k': 'nat', 'v': '$value'},
        app(leanConst('instOfNatNat'), [
          {'k': 'nat', 'v': '$value'},
        ]),
      ]);
  final natDecl = decl('Nat', 'inductive', type);
  final family = decl('Family', 'axiom', pi('n', nat, type));

  ImportedModule convert(List<Object> declarations, List<Object> constants) =>
      LeanToIr(
        LeanExport.fromJson({
          'version': 1,
          'module': 'Foo',
          'declarations': declarations,
          'constants': [natDecl, ...constants],
        }),
        module: 'Imported',
      ).convert();

  /// That [m] reads back as itself.
  void expectReadsBack(ImportedModule m) {
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(outcome.diagnostics.where((d) => d.isError), isEmpty);
  }

  group('a definition by cases', () {
    final shape = leanConst('Shape');
    final unit = leanConst('Unit');
    final motive = pi('t', shape, type);

    /// `Shape`'s two constructors, its `casesOn` and `f.match_1`, whose cases
    /// take a `Unit`, as Lean gives a case without fields.
    List<Object> shapes({required bool withEquation}) => [
      decl('Unit', 'inductive', type),
      decl('Unit.unit', 'constructor', unit),
      decl('Shape', 'inductive', type),
      decl('Shape.first', 'constructor', shape),
      decl('Shape.second', 'constructor', shape),
      decl(
        'Shape.casesOn',
        'definition',
        pi(
          'motive',
          motive,
          pi(
            't',
            shape,
            pi(
              'first',
              app(bvar(1), [leanConst('Shape.first')]),
              pi(
                'second',
                app(bvar(2), [leanConst('Shape.second')]),
                app(bvar(3), [bvar(2)]),
              ),
            ),
          ),
          'implicit',
        ),
        reducible: true,
      ),
      decl(
        'f.match_1',
        'definition',
        pi(
          'motive',
          motive,
          pi(
            'x',
            shape,
            pi(
              'h_1',
              pi('_', unit, app(bvar(2), [leanConst('Shape.first')])),
              pi(
                'h_2',
                pi('_', unit, app(bvar(3), [leanConst('Shape.second')])),
                app(bvar(3), [bvar(2)]),
              ),
            ),
          ),
        ),
        value: withEquation
            ? leanConst('Eq.ndrec')
            : lam(
                'motive',
                motive,
                lam(
                  'x',
                  shape,
                  lam(
                    'h_1',
                    pi('_', unit, app(bvar(2), [leanConst('Shape.first')])),
                    lam(
                      'h_2',
                      pi('_', unit, app(bvar(3), [leanConst('Shape.second')])),
                      app(leanConst('Shape.casesOn'), [
                        bvar(3),
                        bvar(2),
                        app(bvar(1), [leanConst('Unit.unit')]),
                        app(bvar(0), [leanConst('Unit.unit')]),
                      ]),
                    ),
                  ),
                ),
              ),
      ),
      family,
    ];

    /// `∀ (a b : ℕ) (k : Family a → ℕ) (v : Family ([name] a b .first)), k v =
    /// k v`, [name] being by cases: `| .first => a | .second => b`.
    ImportedModule chosen(String name, {bool withEquation = false}) {
      final value = lam(
        'a',
        nat,
        lam(
          'b',
          nat,
          lam(
            's',
            shape,
            app(leanConst('f.match_1'), [
              lam('x', shape, nat),
              bvar(0),
              lam('_', unit, bvar(3)),
              lam('_', unit, bvar(2)),
            ]),
          ),
        ),
      );
      final applied = app(bvar(1), [bvar(0)]);
      return convert(
        [
          decl(
            'Foo.t',
            'theorem',
            pi(
              'a',
              nat,
              pi(
                'b',
                nat,
                pi(
                  'k',
                  pi('_', app(leanConst('Family'), [bvar(1)]), nat),
                  pi(
                    'v',
                    app(leanConst('Family'), [
                      app(leanConst(name), [
                        bvar(2),
                        bvar(1),
                        leanConst('Shape.first'),
                      ]),
                    ]),
                    app(leanConst('Eq', [one]), [nat, applied, applied]),
                  ),
                ),
              ),
            ),
          ),
        ],
        [
          ...shapes(withEquation: withEquation),
          decl(
            name,
            'definition',
            pi('a', nat, pi('b', nat, pi('s', shape, nat))),
            value: value,
          ),
        ],
      );
    }

    test('of category theory unfolds to `casesOn`, and reduces', () {
      final m = chosen('CategoryTheory.choose');
      final choose = m.externs.singleWhere(
        (e) => e.leanName == 'CategoryTheory.choose',
      );
      expect(choose.value, isNotNull);
      final outcome = importAndCheck(m);
      // The `match`'s own constant is written out, and its cases' `Unit` gone.
      expect(outcome.source, contains('unfolds to (ShapeCasesOn{motive := '));
      expect(outcome.source, isNot(contains('Unit')));
      expect(outcome.imported.theorems, hasLength(1));
      expectReadsBack(m);
    });

    test('elsewhere stays opaque', () {
      final m = chosen('Foo.choose');
      final choose = m.externs.singleWhere((e) => e.leanName == 'Foo.choose');
      expect(choose.value, isNull);
      expect(importAndCheck(m).mismatches, contains('t'));
    });

    test('of a type unfolds wherever it is (0.153.0)', () {
      // `Foo.Series a := Family (match .first with | .first => a | .second =>
      // a)`, as `LTSeries α := RelSeries {(a, b) | a < b}`: a `k : Family a →
      // ℕ` takes an element of it.
      final applied = app(bvar(1), [bvar(0)]);
      final m = convert(
        [
          decl(
            'Foo.t',
            'theorem',
            pi(
              'a',
              nat,
              pi(
                'k',
                pi('_', app(leanConst('Family'), [bvar(0)]), nat),
                pi(
                  'v',
                  app(leanConst('Foo.Series'), [bvar(1)]),
                  app(leanConst('Eq', [one]), [nat, applied, applied]),
                ),
              ),
            ),
          ),
        ],
        [
          ...shapes(withEquation: false),
          decl(
            'Foo.Series',
            'definition',
            pi('a', nat, type),
            reducible: true,
            value: lam(
              'a',
              nat,
              app(leanConst('Family'), [
                app(leanConst('f.match_1'), [
                  lam('x', shape, nat),
                  leanConst('Shape.first'),
                  lam('_', unit, bvar(1)),
                  lam('_', unit, bvar(1)),
                ]),
              ]),
            ),
          ),
        ],
      );
      expect(
        m.externs.singleWhere((e) => e.leanName == 'Foo.Series').value,
        isNotNull,
      );
      expectReadsBack(m);
    });

    test('keeps a `match` that carries equations as its own constant', () {
      final m = chosen('CategoryTheory.choose', withEquation: true);
      expect(m.externs.map((e) => e.leanName), contains('f.match_1'));
      expectReadsBack(m);
    });
  });

  test('an application of a λ is reduced wherever it is', () {
    // `fun x => (fun y => g y) x`, under a λ and in an argument.
    const g = LeanConst('g', []);
    const nat = LeanConst('Nat', []);
    const redex = LeanApp(
      LeanLam('y', LeanBinderInfo.defaultInfo, nat, LeanApp(g, LeanBVar(0))),
      LeanBVar(0),
    );
    const wanted = LeanLam(
      'x',
      LeanBinderInfo.defaultInfo,
      nat,
      LeanApp(g, LeanApp(g, LeanBVar(0))),
    );
    final reduced = leanBetaWithin(
      const LeanLam('x', LeanBinderInfo.defaultInfo, nat, LeanApp(g, redex)),
    );
    expect(leanSameTerm(reduced, wanted), isTrue);
  });

  test('a parameter that is a proposition only once unfolded is a '
      'hypothesis', () {
    // `Property := ℕ → Prop`; `Box.mk (P : Property) (n : ℕ) (h : P n) (all :
    // ∀ m : ℕ, P m) : Box`.
    final property = leanConst('Property');
    final m = convert(
      [
        decl(
          'Foo.t',
          'theorem',
          pi(
            'P',
            property,
            pi(
              'n',
              nat,
              pi(
                'h',
                app(bvar(1), [bvar(0)]),
                pi(
                  'all',
                  pi('m', nat, app(bvar(3), [bvar(0)])),
                  app(leanConst('Eq', [one]), [
                    leanConst('Box'),
                    app(leanConst('Box.mk'), [
                      bvar(3),
                      bvar(2),
                      bvar(1),
                      bvar(0),
                    ]),
                    app(leanConst('Box.mk'), [
                      bvar(3),
                      bvar(2),
                      bvar(1),
                      bvar(0),
                    ]),
                  ]),
                ),
              ),
            ),
          ),
        ),
      ],
      [
        decl('Property', 'definition', type, value: pi('n', nat, prop)),
        decl('Box', 'inductive', type),
        decl(
          'Box.mk',
          'constructor',
          pi(
            'P',
            property,
            pi(
              'n',
              nat,
              pi(
                'h',
                app(bvar(1), [bvar(0)]),
                pi(
                  'all',
                  pi('m', nat, app(bvar(3), [bvar(0)])),
                  leanConst('Box'),
                ),
              ),
            ),
          ),
        ),
      ],
    );
    final mk = m.externs.singleWhere((e) => e.leanName == 'Box.mk');
    expect(mk.params.map((p) => p.kind), [
      ContextKind.variable,
      ContextKind.variable,
      ContextKind.hypothesis,
      ContextKind.hypothesis,
    ]);
    expectReadsBack(m);
  });

  test('an eliminator names what its first argument is stated at', () {
    // `Eq.ndrec {α} {a} {motive} (m : motive a) {b} (h : a = b) : motive b`:
    // `m` is read before `h`, which tells `a`.
    Map<String, Object?> equal(Object type, Object x, Object y) =>
        app(leanConst('Eq', [one]), [type, x, y]);
    final ndrec = decl(
      'Eq.ndrec',
      'definition',
      pi(
        'α',
        type,
        pi(
          'a',
          bvar(0),
          pi(
            'motive',
            pi('x', bvar(1), type),
            pi(
              'm',
              app(bvar(0), [bvar(1)]),
              pi(
                'b',
                bvar(3),
                pi(
                  'h',
                  equal(bvar(4), bvar(3), bvar(0)),
                  app(bvar(3), [bvar(1)]),
                ),
                'implicit',
              ),
            ),
            'implicit',
          ),
          'implicit',
        ),
        'implicit',
      ),
    );
    Map<String, Object?> familyOf(Object n) => app(leanConst('Family'), [n]);
    Map<String, Object?> square(Object n) =>
        app(leanConst('HMul.hMul', [zero, zero, zero]), [
          nat,
          nat,
          nat,
          app(leanConst('instHMul', [zero]), [nat, leanConst('instMulNat')]),
          n,
          n,
        ]);
    // At `m : Family 4`, `a = 2` and the motive `Family (x * x)`: `?a * ?a =
    // 4` alone does not tell `?a`.
    final cast = app(leanConst('Eq.ndrec'), [
      nat,
      numeral(2),
      lam('x', nat, familyOf(square(bvar(0)))),
      bvar(1),
      bvar(2),
      bvar(0),
    ]);
    final m = convert(
      [
        decl(
          'Foo.t',
          'theorem',
          pi(
            'b',
            nat,
            pi(
              'm',
              familyOf(numeral(4)),
              pi(
                'h',
                equal(nat, numeral(2), bvar(1)),
                equal(familyOf(square(bvar(2))), cast, cast),
              ),
            ),
          ),
        ),
      ],
      [family, ndrec],
    );
    // As the self-check prints one that does not read back.
    final named = m.statingImplicits(const {'t': null});
    expect(
      const ImportPrinter().print(named),
      contains('EqNdrec{a := 2, motive := '),
    );
    expectReadsBack(named);
  });

  test('a relation of numerals alone states their type', () {
    // `Two.mk (h : 0 < 2)`, natural numbers: bare, they read back as real.
    final positive = app(leanConst('LT.lt', [zero]), [
      nat,
      leanConst('instLTNat'),
      numeral(0),
      numeral(2),
    ]);
    final m = convert(
      [
        decl(
          'Foo.t',
          'theorem',
          pi(
            'h',
            positive,
            app(leanConst('Eq', [one]), [
              leanConst('Two'),
              app(leanConst('Two.mk'), [bvar(0)]),
              app(leanConst('Two.mk'), [bvar(0)]),
            ]),
          ),
        ),
      ],
      [
        decl('Two', 'inductive', type),
        decl('Two.mk', 'constructor', pi('h', positive, leanConst('Two'))),
      ],
    );
    expect(importAndCheck(m).source, contains('(0: ℕ) < 2'));
    expectReadsBack(m);
  });
}
