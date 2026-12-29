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
