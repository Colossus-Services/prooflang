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

/// The importer's equivalences written out (since 0.100.0): a mentioned
/// definition whose value is `Equiv.mk` applied (`Equiv.sigmaEquivProd`)
/// unfolds to it, its auxiliary proofs (`…._proof_1`) and constructor
/// imported as opaque externs for it, so the checker can reduce the
/// equivalence's coercion. An extern only such an unfolding needs is
/// dropped unreported when it does not read back.
void main() {
  // Hand-written exports, in the exporter's format, at `Type` throughout.
  Map<String, Object?> c(String n) => {
    'k': 'const',
    'n': n,
    'ls': const <Object>[],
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
  Map<String, Object?> lam(String n, Object t, Object b) => {
    'k': 'lam',
    'n': n,
    'bi': 'default',
    't': t,
    'b': b,
  };
  const one = {
    'k': 'succ',
    'l': {'k': 'zero'},
  };
  const type0 = {'k': 'sort', 'l': one};
  const prop = {
    'k': 'sort',
    'l': {'k': 'zero'},
  };
  Map<String, Object?> decl(
    String name,
    String kind,
    Object type, {
    Object? value,
  }) => {
    'name': name,
    'kind': kind,
    'module': 'Mathlib.Logic.Equiv.Defs',
    'levelParams': const <String>[],
    'type': type,
    'value': ?value,
  };

  // `Equiv α β`, `Function.LeftInverse g f` (opaque here) and `Equiv.mk`.
  final equiv = decl(
    'Equiv',
    'inductive',
    pi('α', type0, pi('β', type0, type0)),
  );
  final leftInverse = decl(
    'Function.LeftInverse',
    'definition',
    pi(
      'α',
      type0,
      pi(
        'β',
        type0,
        pi(
          'g',
          pi('b', bvar(0), bvar(2)),
          pi('f', pi('a', bvar(2), bvar(2)), prop),
        ),
        'implicit',
      ),
      'implicit',
    ),
  );
  // {α β : Type} (toFun : α → β) (invFun : β → α)
  // (left_inv : LeftInverse invFun toFun) (right_inv : LeftInverse toFun
  // invFun) : Equiv α β
  final mk = decl(
    'Equiv.mk',
    'constructor',
    pi(
      'α',
      type0,
      pi(
        'β',
        type0,
        pi(
          'toFun',
          pi('a', bvar(1), bvar(1)),
          pi(
            'invFun',
            pi('b', bvar(1), bvar(3)),
            pi(
              'left_inv',
              app(c('Function.LeftInverse'), [
                bvar(3),
                bvar(2),
                bvar(0),
                bvar(1),
              ]),
              pi(
                'right_inv',
                app(c('Function.LeftInverse'), [
                  bvar(3),
                  bvar(4),
                  bvar(2),
                  bvar(1),
                ]),
                app(c('Equiv'), [bvar(5), bvar(4)]),
              ),
            ),
          ),
        ),
        'implicit',
      ),
      'implicit',
    ),
  );
  // The identity function on `α` (bound one λ out), and its proof.
  Map<String, Object?> id(int alpha) => lam('x', bvar(alpha), bvar(0));
  final proof = decl(
    'Swap._proof_1',
    'theorem',
    pi(
      'α',
      type0,
      app(c('Function.LeftInverse'), [bvar(0), bvar(0), id(0), id(0)]),
    ),
  );
  // `Swap α : Equiv α α := ⟨id, id, Swap._proof_1 α, Swap._proof_1 α⟩`.
  Map<String, Object?> swap({required bool literal}) => decl(
    'Swap',
    'definition',
    pi('α', type0, app(c('Equiv'), [bvar(0), bvar(0)])),
    value: lam(
      'α',
      type0,
      literal
          ? app(c('Equiv.mk'), [
              bvar(0),
              bvar(0),
              id(0),
              id(0),
              app(c('Swap._proof_1'), [bvar(0)]),
              app(c('Swap._proof_1'), [bvar(0)]),
            ])
          // Another value mentioning the auxiliary proof: no literal.
          : app(c('Other'), [
              app(c('Swap._proof_1'), [bvar(0)]),
            ]),
    ),
  );
  final other = decl(
    'Other',
    'definition',
    pi(
      'α',
      type0,
      pi(
        'h',
        app(c('Function.LeftInverse'), [bvar(0), bvar(0), id(0), id(0)]),
        app(c('Equiv'), [bvar(1), bvar(1)]),
      ),
      'implicit',
    ),
  );
  // `∀ α : Type, Swap α = Swap α`: what makes the import mention `Swap`.
  final theorem = {
    'name': 'Foo.t',
    'kind': 'theorem',
    'module': 'Foo',
    'levelParams': const <String>[],
    'type': pi(
      'α',
      type0,
      app(
        {
          'k': 'const',
          'n': 'Eq',
          'ls': [one],
        },
        [
          app(c('Equiv'), [bvar(0), bvar(0)]),
          app(c('Swap'), [bvar(0)]),
          app(c('Swap'), [bvar(0)]),
        ],
      ),
    ),
  };

  ImportedModule convert({required bool literal}) => LeanToIr(
    LeanExport.fromJson({
      'version': 1,
      'module': 'Foo',
      'declarations': [theorem],
      'constants': [
        equiv,
        leftInverse,
        mk,
        proof,
        swap(literal: literal),
        if (!literal) other,
      ],
    }),
    module: 'Imported',
  ).convert();

  test('unfolds to Equiv.mk, with its constructor and proof as externs', () {
    final m = convert(literal: true);
    final swapExtern = m.externs.singleWhere((e) => e.leanName == 'Swap');
    final mkExtern = m.externs.singleWhere((e) => e.leanName == 'Equiv.mk');
    final proofExtern = m.externs.singleWhere(
      (e) => e.leanName == 'Swap._proof_1',
    );
    final value = swapExtern.value;
    expect(value, isNotNull);
    final referenced = referencedConstants(value!);
    expect(referenced, containsAll([mkExtern.ref, proofExtern.ref]));
    // The constructor and the proof are opaque.
    expect(mkExtern.value, isNull);
    expect(proofExtern.value, isNull);
    final outcome = importAndCheck(m);
    expect(
      outcome.source,
      contains(
        '= Swap from Mathlib.Logic.Equiv.Defs unfolds to EquivMk((λ x: α ↦ '
        'x), (λ x: α ↦ x), Swap_proof_1(α), Swap_proof_1(α))',
      ),
    );
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(outcome.diagnostics.where((d) => d.isError), isEmpty);
  });

  test('another value mentioning an auxiliary proof stays opaque', () {
    final m = convert(literal: false);
    final swapExtern = m.externs.singleWhere((e) => e.leanName == 'Swap');
    expect(swapExtern.value, isNull);
    expect(m.externs.where((e) => e.leanName == 'Swap._proof_1'), isEmpty);
  });

  group(
    'an unfolding may add a definition that gives a structure (0.149.0)',
    () {
      // `Outer α := inner α`, `inner` having `Swap`'s value under [inner] and
      // nothing else mentioning it, as `coyoneda` is `yoneda.flip`.
      ImportedModule through(String inner, {bool literal = true}) {
        Map<String, Object?> outer(Object value) => app(c('Outer'), [value]);
        return LeanToIr(
          LeanExport.fromJson({
            'version': 1,
            'module': 'Foo',
            'declarations': [
              {
                ...theorem,
                'type': pi(
                  'α',
                  type0,
                  app(
                    {
                      'k': 'const',
                      'n': 'Eq',
                      'ls': [one],
                    },
                    [
                      app(c('Equiv'), [bvar(0), bvar(0)]),
                      outer(bvar(0)),
                      outer(bvar(0)),
                    ],
                  ),
                ),
              },
            ],
            'constants': [
              equiv,
              leftInverse,
              mk,
              proof,
              other,
              {...swap(literal: literal), 'name': inner},
              decl(
                'Outer',
                'definition',
                pi('α', type0, app(c('Equiv'), [bvar(0), bvar(0)])),
                value: lam('α', type0, app(c(inner), [bvar(0)])),
              ),
            ],
          }),
          module: 'Imported',
        ).convert();
      }

      bool unfolds(ImportedModule m, String lean) =>
          m.externs.any((e) => e.leanName == lean && e.value != null);

      test("of category theory's", () {
        final m = through('CategoryTheory.swap');
        expect(unfolds(m, 'Outer'), isTrue);
        expect(unfolds(m, 'CategoryTheory.swap'), isTrue);
        final outcome = importAndCheck(m);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
      });

      test('no other', () {
        expect(unfolds(through('Foo.swap'), 'Outer'), isFalse);
      });

      test(
        'one that gives none too, where it is the whole value (0.154.0)',
        () {
          // As `kernel f` is a `limit`, which itself stays opaque.
          final m = through('CategoryTheory.swap', literal: false);
          expect(unfolds(m, 'Outer'), isTrue);
          expect(unfolds(m, 'CategoryTheory.swap'), isFalse);
          final outcome = importAndCheck(m);
          expect(outcome.mismatches, isEmpty, reason: outcome.source);
        },
      );
    },
  );

  test('an extern only an unfolding needs is dropped unreported', () {
    final m = convert(literal: true);
    final proofExtern = m.externs.singleWhere(
      (e) => e.leanName == 'Swap._proof_1',
    );
    final dropped = m.without({proofExtern.ref.name}, 'dropped');
    // The unfolding that mentions it goes, the extern stays, opaque.
    final swapExtern = dropped.externs.singleWhere((e) => e.leanName == 'Swap');
    expect(swapExtern.value, isNull);
    expect(dropped.theorems, hasLength(1));
    expect(dropped.problems, isEmpty);
    // `Function.LeftInverse` only the unfolding's externs' types mention
    // (`Equiv.mk`'s, the proof's): it and they go unreported.
    final inverse = m.externs.singleWhere(
      (e) => e.leanName == 'Function.LeftInverse',
    );
    final chain = m.without({inverse.ref.name}, 'dropped');
    expect(chain.problems, isEmpty);
    expect(chain.externs.where((e) => e.leanName == 'Equiv.mk'), isEmpty);
    expect(chain.theorems, hasLength(1));
    // An extern that was asked for (a definition imported as one: it has
    // an origin) is reported, though nothing mentions it.
    final asked = ImportedModule(
      module: m.module,
      externs: m.externs,
      definitions: const [],
      theorems: const [],
      hashes: m.hashes,
      problems: const [],
      origins: {swapExtern.ref: 'Swap'},
    );
    expect(
      asked
          .without({swapExtern.ref.name}, 'dropped')
          .problems
          .map((p) => p.declaration),
      ['Swap'],
    );
    // A declaration mentions `Swap`: dropped, it is reported.
    final swapDropped = m.without({swapExtern.ref.name}, 'dropped');
    expect(swapDropped.problems, isNotEmpty);
  });

  group('an argument whose declared type is not the implicit Lean gives', () {
    // `PLift`, its constructor and projection (marked), `Nat` and `Fin`;
    // `pick {α} (a : α) : α`, and `g n : Fin (PLift.down (PLift.up n))`,
    // a type Lean's term states reduced, as a `@[simps]` lemma's `F` is.
    const levelU = {'k': 'param', 'n': 'u'};
    const sortU = {'k': 'sort', 'l': levelU};
    const typeU = {
      'k': 'sort',
      'l': {'k': 'succ', 'l': levelU},
    };
    Map<String, Object?> cu(String n, List<Object> ls) => {
      'k': 'const',
      'n': n,
      'ls': ls,
    };
    Map<String, Object?> prelude(
      String name,
      String kind,
      Object type, {
      Map<String, Object?>? projection,
      List<String> levels = const ['u'],
    }) => {
      'name': name,
      'kind': kind,
      'module': 'Init.Prelude',
      'levelParams': levels,
      'type': type,
      'projection': ?projection,
    };
    final plift = prelude('PLift', 'inductive', pi('α', sortU, typeU));
    final up = prelude(
      'PLift.up',
      'constructor',
      pi(
        'α',
        sortU,
        pi('down', bvar(0), app(cu('PLift', [levelU]), [bvar(1)])),
        'implicit',
      ),
    );
    final down = prelude(
      'PLift.down',
      'definition',
      pi(
        'α',
        sortU,
        pi('self', app(cu('PLift', [levelU]), [bvar(0)]), bvar(1)),
        'implicit',
      ),
      projection: const {'constructor': 'PLift.up', 'params': 1, 'field': 0},
    );
    final nat = prelude('Nat', 'inductive', type0, levels: const []);
    final fin = prelude(
      'Fin',
      'definition',
      pi('n', c('Nat'), type0),
      levels: const [],
    );
    final pick = prelude(
      'Foo.pick',
      'axiom',
      pi('α', type0, pi('a', bvar(0), bvar(1)), 'implicit'),
      levels: const [],
    );
    // `Fin (PLift.down (PLift.up n))`, or with [reduced] `Fin n`.
    Map<String, Object?> finOf(Object n) => app(c('Fin'), [n]);
    Map<String, Object?> downUp(Object n) => app(cu('PLift.down', [one]), [
      c('Nat'),
      app(cu('PLift.up', [one]), [c('Nat'), n]),
    ]);
    Map<String, Object?> g({required bool reduced}) => prelude(
      'Foo.g',
      'axiom',
      pi('n', c('Nat'), finOf(reduced ? bvar(0) : downUp(bvar(0)))),
      levels: const [],
    );
    // `∀ n, @pick (Fin n) (g n) = g n`.
    final theorem = {
      'name': 'Foo.t',
      'kind': 'theorem',
      'module': 'Foo',
      'levelParams': const <String>[],
      'type': pi(
        'n',
        c('Nat'),
        app(
          {
            'k': 'const',
            'n': 'Eq',
            'ls': [one],
          },
          [
            finOf(bvar(0)),
            app(c('Foo.pick'), [
              finOf(bvar(0)),
              app(c('Foo.g'), [bvar(0)]),
            ]),
            app(c('Foo.g'), [bvar(0)]),
          ],
        ),
      ),
    };
    ImportOutcome imported({required bool reduced}) {
      final m = LeanToIr(
        LeanExport.fromJson({
          'version': 1,
          'module': 'Foo',
          'declarations': [theorem],
          'constants': [plift, up, down, nat, fin, pick, g(reduced: reduced)],
        }),
        module: 'Imported',
      ).convert();
      expect(m.problems, isEmpty);
      return importAndCheck(m);
    }

    test('is ascribed with it', () {
      final outcome = imported(reduced: false);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('FooPick((FooG(n): Fin(n)))'));
    });

    test('unless the two agree as written', () {
      final outcome = imported(reduced: true);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('FooPick(FooG(n))'));
    });
  });
}
