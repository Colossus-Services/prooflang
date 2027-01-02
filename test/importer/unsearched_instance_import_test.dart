// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'package:prooflang/src/cli/import_command.dart';
import 'package:prooflang/src/importer/lean_export.dart';
import 'package:prooflang/src/importer/lean_to_ir.dart';
import 'package:test/test.dart';

/// Instances Lean's search does not find, as it unfolds no definition to
/// compare two types (since 0.150.0): the import left each to search, and Lean
/// rejected what it generated. Lean itself checks them on
/// `Probability.Kernel.Composition.MapComap`, `CategoryTheory.Monoidal.Grp`
/// and `CategoryTheory.Sites.Hypercover.Zero` (the
/// `import_roundtrip_*_test.dart` pins).
void main() {
  // Hand-written exports, in the exporter's format.
  const zero = {'k': 'zero'};
  const one = {'k': 'succ', 'l': zero};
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
  Map<String, Object?> decl(
    String name,
    String kind,
    Object type, {
    Object? value,
    Map<String, Object?>? projection,
  }) => {
    'name': name,
    'kind': kind,
    'module': 'Foo',
    'levelParams': const <String>[],
    'type': type,
    'value': ?value,
    'projection': ?projection,
  };

  final nat = leanConst('Nat');
  Map<String, Object?> ready(Object n) => app(leanConst('Ready'), [n]);
  Map<String, Object?> equal(Object x) =>
      app(leanConst('Eq', [one]), [nat, x, x]);

  // `Ready : ℕ → Type`, a class once a binder takes an instance of it, and
  // `size : (n : ℕ) → [Ready n] → ℕ`.
  final base = [
    decl('Nat', 'inductive', type),
    decl('Ready', 'inductive', pi('n', nat, type)),
    decl(
      'size',
      'definition',
      pi('n', nat, pi('self', ready(bvar(0)), nat, 'instImplicit')),
    ),
  ];

  ImportedModule convert(List<Object> declarations, List<Object> constants) =>
      LeanToIr(
        LeanExport.fromJson({
          'version': 1,
          'module': 'Foo',
          'declarations': declarations,
          'constants': [...base, ...constants],
        }),
        module: 'Imported',
      ).convert();

  test('one at a definition of the module is given by name', () {
    // `theorem Foo.t (n : ℕ) [h : Ready (Foo.fst n)] : n = n`: the cited
    // theorem has Mathlib's `Foo.fst`, the hypothesis the import's.
    String proofOf(Object at) => importAndCheck(
      convert([
        decl(
          'Foo.fst',
          'definition',
          pi('n', nat, nat),
          value: {
            'k': 'lam',
            'n': 'n',
            'bi': 'default',
            't': nat,
            'b': bvar(0),
          },
        ),
        decl(
          'Foo.t',
          'theorem',
          pi('n', nat, pi('h', ready(at), equal(bvar(1)), 'instImplicit')),
        ),
      ], const []),
    ).source;
    expect(
      proofOf(app(leanConst('Foo.fst'), [bvar(0)])),
      contains('@_root_.Foo.t n h'),
    );
    expect(proofOf(bvar(0)), contains('@_root_.Foo.t n _'));
  });

  /// Theorem `t` as [m] is printed.
  String statementOf(ImportedModule m) {
    final source = importAndCheck(m).source;
    return source.substring(source.indexOf('theorem t'));
  }

  test("one an extern takes at the module's own definition is stated "
      '(0.154.0)', () {
    // `∀ (n : ℕ) [h : Ready (Foo.fst n)], lift n = lift n`, for a mentioned
    // `lift : (n : ℕ) → [Ready (Foo.fst n)] → ℕ`, as `lift₃` takes a pullback
    // at `fst'`: Lean's search does not see that the import's `fst` is
    // Mathlib's.
    ImportedModule taking(Object Function(Object) at) {
      final lift = app(leanConst('lift'), [bvar(1), bvar(0)]);
      return convert(
        [
          decl(
            'Foo.fst',
            'definition',
            pi('n', nat, nat),
            value: {
              'k': 'lam',
              'n': 'n',
              'bi': 'default',
              't': nat,
              'b': bvar(0),
            },
          ),
          decl(
            'Foo.t',
            'theorem',
            pi(
              'n',
              nat,
              pi('h', ready(at(bvar(0))), equal(lift), 'instImplicit'),
            ),
          ),
        ],
        [
          decl(
            'lift',
            'definition',
            pi('n', nat, pi('self', ready(at(bvar(0))), nat, 'instImplicit')),
          ),
        ],
      );
    }

    expect(
      statementOf(taking((n) => app(leanConst('Foo.fst'), [n]))),
      contains('lift(n){h}'),
    );
    expect(statementOf(taking((n) => n)), contains('lift(n) = lift(n)'));
  });

  test('`inferInstance` at a given instance is that instance (0.159.0)', () {
    // `∀ (n : ℕ) [h : Ready n], size n = size n`, where the instance is
    // `@inferInstance (Ready n) h`: its own `[i : α]` is of no class that can be
    // named.
    final size = app(leanConst('size'), [
      bvar(1),
      app(leanConst('inferInstance', [one]), [ready(bvar(1)), bvar(0)]),
    ]);
    final m = convert(
      [
        decl(
          'Foo.t',
          'theorem',
          pi('n', nat, pi('h', ready(bvar(0)), equal(size), 'instImplicit')),
        ),
      ],
      [
        {
          ...decl(
            'inferInstance',
            'definition',
            pi(
              'α',
              {
                'k': 'sort',
                'l': {'k': 'param', 'n': 'u'},
              },
              pi('i', bvar(0), bvar(1), 'instImplicit'),
              'implicit',
            ),
          ),
          'levelParams': ['u'],
        },
      ],
    );
    expect(m.theorems, hasLength(1));
    expect(importAndCheck(m).mismatches, isEmpty);
    expect(statementOf(m), contains('size(n){h} = size(n){h}'));
  });

  test('a definition with `inferInstance` in its body stays by name '
      '(0.159.0)', () {
    // `def Foo.double (n : ℕ) [Ready n] : ℕ := size n`, the instance passed on
    // by `inferInstance` or as it is: a copy of the first does not unfold.
    ImportedModule defining({required bool inferred}) {
      const sort = {
        'k': 'sort',
        'l': {'k': 'param', 'n': 'u'},
      };
      final instance = inferred
          ? app(leanConst('inferInstance', [one]), [ready(bvar(1)), bvar(0)])
          : bvar(0);
      Map<String, Object?> lam(
        String name,
        Object domain,
        Object body, [
        String info = 'default',
      ]) => {'k': 'lam', 'n': name, 'bi': info, 't': domain, 'b': body};
      return convert(
        [
          decl(
            'Foo.double',
            'definition',
            pi('n', nat, pi('h', ready(bvar(0)), nat, 'instImplicit')),
            value: lam(
              'n',
              nat,
              lam(
                'h',
                ready(bvar(0)),
                app(leanConst('size'), [bvar(1), instance]),
                'instImplicit',
              ),
            ),
          ),
        ],
        [
          {
            ...decl(
              'inferInstance',
              'definition',
              pi(
                'α',
                sort,
                pi('i', bvar(0), bvar(1), 'instImplicit'),
                'implicit',
              ),
            ),
            'levelParams': ['u'],
          },
        ],
      );
    }

    expect(defining(inferred: false).definitions, hasLength(1));
    final inferred = defining(inferred: true);
    expect(inferred.definitions, isEmpty);
    expect(inferred.externs.map((e) => e.leanName), contains('Foo.double'));
  });

  test('a member of a family at an index of another type is stated', () {
    // `∀ (a : ℕ) (f : Index a → ℕ) (h : ∀ i : Index a, Ready (f i)) (i :
    // Index _), size (f i) = size (f i)` at `h i`.
    ImportedModule at(Object index) {
      final size = app(leanConst('size'), [
        app(bvar(2), [bvar(0)]),
        app(bvar(1), [bvar(0)]),
      ]);
      return convert(
        [
          decl(
            'Foo.t',
            'theorem',
            pi(
              'a',
              nat,
              pi(
                'f',
                pi('i', app(leanConst('Index'), [bvar(0)]), nat),
                pi(
                  'h',
                  pi(
                    'i',
                    app(leanConst('Index'), [bvar(1)]),
                    ready(app(bvar(1), [bvar(0)])),
                  ),
                  pi('i', app(leanConst('Index'), [index]), equal(size)),
                  'instImplicit',
                ),
              ),
            ),
          ),
        ],
        [
          decl('Index', 'definition', pi('n', nat, type)),
          decl('next', 'definition', pi('n', nat, nat)),
        ],
      );
    }

    expect(statementOf(at(bvar(2))), contains(': size(f(i)) = '));
    expect(
      statementOf(at(app(leanConst('next'), [bvar(2)]))),
      contains(': size(f(i)){h(i)} = '),
    );
  });

  test('one of two binders of a class that itself takes an instance is stated '
      '(0.153.0)', () {
    // `∀ (n : ℕ) [r : Ready n] (h h' : Built n), made n = made n` at `h`, as
    // `DayConvolution.uniqueUpToIso`'s two `DayConvolution F G`, a class that
    // takes the categories' instances.
    Map<String, Object?> built(Object n, Object r) =>
        app(leanConst('Built'), [n, r]);
    ImportedModule withBinders({required bool two}) {
      final made = app(leanConst('made'), [
        bvar(two ? 3 : 2),
        bvar(two ? 2 : 1),
        bvar(two ? 1 : 0),
      ]);
      return convert(
        [
          decl(
            'Foo.t',
            'theorem',
            pi(
              'n',
              nat,
              pi(
                'r',
                ready(bvar(0)),
                pi(
                  'h',
                  built(bvar(1), bvar(0)),
                  two
                      ? pi("h'", built(bvar(2), bvar(1)), equal(made))
                      : equal(made),
                ),
                'instImplicit',
              ),
            ),
          ),
        ],
        [
          decl(
            'Built',
            'inductive',
            pi('n', nat, pi('r', ready(bvar(0)), type, 'instImplicit')),
          ),
          decl(
            'made',
            'definition',
            pi(
              'n',
              nat,
              pi(
                'r',
                ready(bvar(0)),
                pi('b', built(bvar(1), bvar(0)), nat, 'instImplicit'),
                'instImplicit',
              ),
            ),
          ),
        ],
      );
    }

    expect(statementOf(withBinders(two: false)), contains('made(n) = '));
    final stated = statementOf(withBinders(two: true));
    expect(stated, isNot(contains('made(n) = ')));
    expect(stated, matches(RegExp(r"made\(n\)\{[^}]*\bh\}")));
  });

  test('one of a type variable at a definition that unfolds to it is refused '
      '(0.153.0)', () {
    // `∀ (α : Type) [h : Field α], @count (Tangent α) h = …`, as
    // `mpullback_mfderivWithin_apply_smul` has a field's instance at its
    // tangent space, which Lean's search does not unfold.
    Map<String, Object?> field(Object at) => app(leanConst('Field'), [at]);
    ImportedModule at(Object Function(Object) carrier) => convert(
      [
        decl(
          'Foo.t',
          'theorem',
          pi(
            'α',
            type,
            pi(
              'h',
              field(bvar(0)),
              equal(app(leanConst('count'), [carrier(bvar(1)), bvar(0)])),
              'instImplicit',
            ),
          ),
        ),
      ],
      [
        decl('Field', 'inductive', pi('α', type, type)),
        decl(
          'count',
          'definition',
          pi('α', type, pi('self', field(bvar(0)), nat, 'instImplicit')),
        ),
        decl(
          'Tangent',
          'definition',
          pi('α', type, type),
          value: {
            'k': 'lam',
            'n': 'α',
            'bi': 'default',
            't': type,
            'b': bvar(0),
          },
        ),
      ],
    );
    expect(statementOf(at((a) => a)), contains('count(α) = count(α)'));
    final refused = at((a) => app(leanConst('Tangent'), [a]));
    expect(
      refused.problems.join('\n'),
      contains('count at an instance of the type a definition unfolds to'),
    );
    expect(refused.theorems, isEmpty);
  });

  test('a law of an operation is a class (0.153.0)', () {
    // `∀ (op : ℕ → ℕ → ℕ) [hc : Std.Commutative op], fold op = fold op`, as
    // `Finset.fold`, whose instance argument had no class.
    final operation = pi('a', nat, pi('b', nat, nat));
    Map<String, Object?> commutative(Object op) =>
        app(leanConst('Std.Commutative', [one]), [nat, op]);
    final m = convert(
      [
        decl(
          'Foo.t',
          'theorem',
          pi(
            'op',
            operation,
            pi(
              'hc',
              commutative(bvar(0)),
              equal(app(leanConst('fold'), [bvar(1), bvar(0)])),
              'instImplicit',
            ),
          ),
        ),
      ],
      [
        {
          ...decl(
            'Std.Commutative',
            'inductive',
            pi(
              'α',
              const {
                'k': 'sort',
                'l': {
                  'k': 'succ',
                  'l': {'k': 'param', 'n': 'u'},
                },
              },
              pi('op', pi('a', bvar(0), pi('b', bvar(1), bvar(2))), const {
                'k': 'sort',
                'l': zero,
              }),
              'implicit',
            ),
          ),
          'levelParams': const ['u'],
        },
        decl(
          'fold',
          'definition',
          pi(
            'op',
            operation,
            pi('hc', commutative(bvar(0)), nat, 'instImplicit'),
          ),
        ),
      ],
    );
    expect(m.problems, isEmpty);
    expect(importAndCheck(m).mismatches, isEmpty);
    expect(statementOf(m), contains('hc: Commutative(op)'));
  });

  group("one at a definition's field, found only unfolding it,", () {
    Map<String, Object?> sizeAt(Object point) =>
        app(leanConst('size'), [point, leanConst('readyOne')]);
    Map<String, Object?> pointOf(Object pack) =>
        app(leanConst('Pack.point'), [pack]);

    /// [declaration], with `readyOne : Ready one` and `empty : Pack`, which is
    /// `⟨one⟩`.
    ImportedModule declaring(Object declaration) {
      return convert(
        [declaration],
        [
          decl('one', 'definition', nat),
          decl('readyOne', 'definition', ready(leanConst('one'))),
          decl('Pack', 'inductive', type),
          decl('Pack.mk', 'constructor', pi('point', nat, leanConst('Pack'))),
          decl(
            'Pack.point',
            'definition',
            pi('self', leanConst('Pack'), nat),
            projection: const {
              'constructor': 'Pack.mk',
              'params': 0,
              'field': 0,
            },
          ),
          decl('empty', 'definition', leanConst('Pack')),
        ],
      );
    }

    test('is stated', () {
      String at(Object point) => statementOf(
        declaring(decl('Foo.t', 'theorem', equal(sizeAt(point)))),
      );
      expect(at(leanConst('one')), contains(': size(one) = '));
      expect(at(pointOf(leanConst('empty'))), contains('{readyOne} = '));
    });

    test('is, where a structure literal starts from the definition', () {
      // `def Foo.d : ℕ := let __src := empty; size __src.point`.
      final m = declaring(
        decl(
          'Foo.d',
          'definition',
          nat,
          value: {
            'k': 'let',
            'n': '__src',
            't': leanConst('Pack'),
            'v': leanConst('empty'),
            'b': sizeAt(pointOf(bvar(0))),
          },
        ),
      );
      final source = importAndCheck(m).source;
      expect(
        source.substring(source.indexOf('definition d')),
        contains('{readyOne}'),
      );
    });
  });
}
