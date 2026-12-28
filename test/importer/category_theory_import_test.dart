// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:prooflang/src/cli/import_command.dart';
import 'package:prooflang/src/importer/lean_export.dart';
import 'package:prooflang/src/importer/lean_to_ir.dart';
import 'package:test/test.dart';

/// What importing Mathlib's category theory needs of the importer (since
/// 0.144.0), on small constants of the same shapes: the implicit binders of a
/// λ (`Functor.map` in a functor written out), a projection whose field is a
/// function (`Functor.obj`), and a local instance of a type written otherwise
/// (`colimit.post_post`'s `haveI := h`).
void main() {
  // Hand-written exports, in the exporter's format.
  const one = {
    'k': 'succ',
    'l': {'k': 'zero'},
  };
  const type0 = {'k': 'sort', 'l': one};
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
  Map<String, Object?> binder(
    String kind,
    String name,
    Object domain,
    Object body, [
    String info = 'default',
  ]) => {'k': kind, 'n': name, 'bi': info, 't': domain, 'b': body};
  Map<String, Object?> decl(
    String name,
    String kind,
    Object type, {
    Map<String, Object?>? projection,
  }) => {
    'name': name,
    'kind': kind,
    'module': 'Foo',
    'levelParams': const <String>[],
    'type': type,
    'projection': ?projection,
  };

  final nat = leanConst('Nat');
  final natDecl = decl('Nat', 'inductive', type0);
  final finDecl = decl('Fin', 'definition', binder('pi', 'n', nat, type0));
  final natToNat = binder('pi', 'a', nat, nat);

  ImportedModule convert(Object statement, List<Object> constants) => LeanToIr(
    LeanExport.fromJson({
      'version': 1,
      'module': 'Foo',
      'declarations': [decl('Foo.t', 'theorem', statement)],
      'constants': [natDecl, finDecl, ...constants],
    }),
    module: 'Imported',
  ).convert();

  /// That [m] reads back as itself.
  void expectReadsBack(ImportedModule m) {
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(outcome.diagnostics.where((d) => d.isError), isEmpty);
  }

  test('a λ keeps its implicit binder', () {
    // `∀ P : ({x : ℕ} → ℕ) → Type, P (fun {x} => x) = P (fun {x} => x)`.
    final implicitFunction = binder('pi', 'x', nat, nat, 'implicit');
    final applied = app(bvar(0), [
      binder('lam', 'x', nat, bvar(0), 'implicit'),
    ]);
    final m = convert(
      binder(
        'pi',
        'P',
        binder('pi', 'f', implicitFunction, type0),
        app(
          leanConst('Eq', [
            {'k': 'succ', 'l': one},
          ]),
          [type0, applied, applied],
        ),
      ),
      const [],
    );
    expect(m.theorems, hasLength(1));
    expect(importAndCheck(m).source, contains('λ {x: ℕ} ↦ x'));
    expectReadsBack(m);
  });

  test('a projection of a function counts the arguments after it', () {
    // `structure Fn where run : ℕ → ℕ`; `∀ (g : ℕ → ℕ) (n : ℕ) (i : Fin
    // ((Fn.mk g).run n)) (j : Fin (g n)), i = j`, one type once it reduces.
    final fn = leanConst('Fn');
    final m = convert(
      binder(
        'pi',
        'g',
        natToNat,
        binder(
          'pi',
          'n',
          nat,
          binder(
            'pi',
            'i',
            app(leanConst('Fin'), [
              app(leanConst('Fn.run'), [
                app(leanConst('Fn.mk'), [bvar(1)]),
                bvar(0),
              ]),
            ]),
            binder(
              'pi',
              'j',
              app(leanConst('Fin'), [
                app(bvar(2), [bvar(1)]),
              ]),
              app(leanConst('Eq', [one]), [
                app(leanConst('Fin'), [
                  app(bvar(3), [bvar(2)]),
                ]),
                bvar(1),
                bvar(0),
              ]),
            ),
          ),
        ),
      ),
      [
        decl('Fn', 'inductive', type0),
        decl('Fn.mk', 'constructor', binder('pi', 'run', natToNat, fn)),
        decl(
          'Fn.run',
          'definition',
          binder('pi', 'self', fn, natToNat),
          projection: const {'constructor': 'Fn.mk', 'params': 0, 'field': 0},
        ),
      ],
    );
    final run = m.externs.singleWhere((e) => e.leanName == 'Fn.run');
    final constructor = m.externs.singleWhere((e) => e.leanName == 'Fn.mk');
    expect(
      run.projection,
      IrExternProjection(constructor.ref, 0, arguments: 1),
    );
    final json = IrJson.decl(run, null)['projection']! as Map;
    expect(json['arguments'], 1);
    expectReadsBack(m);
  });

  group('a local instance', () {
    /// `∀ (a b : ℕ) [h : Ready (join a b)], size (join …) = size (join …)`,
    /// `size : (n : ℕ) → [Ready n] → ℕ` given `h`, at `join a b`, or at `join
    /// b a` when [swapped].
    ImportedModule sizes({required bool swapped}) {
      final wanted = app(leanConst('join'), [
        bvar(swapped ? 1 : 2),
        bvar(swapped ? 2 : 1),
      ]);
      final size = app(leanConst('size'), [wanted, bvar(0)]);
      return convert(
        binder(
          'pi',
          'a',
          nat,
          binder(
            'pi',
            'b',
            nat,
            binder(
              'pi',
              'h',
              app(leanConst('Ready'), [
                app(leanConst('join'), [bvar(1), bvar(0)]),
              ]),
              app(leanConst('Eq', [one]), [nat, size, size]),
              'instImplicit',
            ),
          ),
        ),
        [
          decl('Ready', 'inductive', binder('pi', 'n', nat, type0)),
          decl(
            'join',
            'definition',
            binder('pi', 'm', nat, binder('pi', 'n', nat, nat)),
          ),
          decl(
            'size',
            'definition',
            binder(
              'pi',
              'n',
              nat,
              binder(
                'pi',
                'self',
                app(leanConst('Ready'), [bvar(0)]),
                nat,
                'instImplicit',
              ),
            ),
          ),
        ],
      );
    }

    /// The first instance argument of `size` in the statement of [m].
    IrTerm instanceOf(ImportedModule m) {
      IrTerm? found;
      visitTerm(m.theorems.single.statement, (t, _) {
        final (head, args) = appSpine(t);
        if (head is IrConst && args.length == 2) {
          if (m.externs.any((e) => e.ref == head.ref && e.leanName == 'size')) {
            found ??= args.last;
          }
        }
      });
      return found!;
    }

    // Its type mentions the statement's own variables, as every one does.
    test('of the type wanted is left to search', () {
      final m = sizes(swapped: false);
      expect(instanceOf(m), isA<IrHole>());
      expectReadsBack(m);
    });

    test(
      "search takes last, after `open Classical`'s, is stated (0.145.0)",
      () {
        // `∀ A : Type, size A = size A`, its instance the constant [instance]
        // at `A`: `decidableEq_of_subsingleton` has a priority below
        // `Classical.propDecidable`'s, which the generated Lean may open.
        ImportedModule given(String instance) {
          final ready = app(leanConst('Ready'), [bvar(0)]);
          final size = app(leanConst('size'), [
            bvar(0),
            app(leanConst(instance), [bvar(0)]),
          ]);
          return convert(
            binder(
              'pi',
              'A',
              type0,
              app(leanConst('Eq', [one]), [nat, size, size]),
            ),
            [
              decl('Ready', 'inductive', binder('pi', 'A', type0, type0)),
              decl(instance, 'definition', binder('pi', 'A', type0, ready)),
              decl(
                'size',
                'definition',
                binder(
                  'pi',
                  'A',
                  type0,
                  binder('pi', 'self', ready, nat, 'instImplicit'),
                ),
              ),
            ],
          );
        }

        expect(instanceOf(given('Foo.ready')), isA<IrHole>());
        expect(
          instanceOf(given('decidableEq_of_subsingleton')),
          isNot(isA<IrHole>()),
        );
        // Since 0.148.0 also one for a predicate composed with a function,
        // which search does not see in `x ∈ f ⁻¹' s` (`Set.piecewise_comp`).
        expect(
          instanceOf(given('instDecidablePredComp')),
          isNot(isA<IrHole>()),
        );
      },
    );

    test('of the same constant at other arguments is stated', () {
      // Lean's search does not unfold `join` to see the two are equal.
      expect(instanceOf(sizes(swapped: true)), isA<IrBVar>());
    });
  });
}
