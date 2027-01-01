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
  const prop = {
    'k': 'sort',
    'l': {'k': 'zero'},
  };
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
    Object? value,
    int? structureArguments,
    bool reducible = false,
  }) => {
    'name': name,
    'kind': kind,
    'module': 'Foo',
    'levelParams': const <String>[],
    'type': type,
    'projection': ?projection,
    'value': ?value,
    'structureArguments': ?structureArguments,
    if (reducible) 'reducible': true,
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

  group('a definition of category theory (0.154.0)', () {
    /// The Lean names of the externs of `made n = made n`, each with whether
    /// it unfolds: `made n := [value]`, of the structure `[root].Pair`, whose
    /// constructor takes a number and a proof that it is itself. `[root].of`,
    /// which gives the constructor both, is an `abbrev` where [abbreviates].
    Map<String, bool> unfolding(
      String root,
      Object value, {
      bool abbreviates = false,
    }) {
      final pair = leanConst('$root.Pair');
      Map<String, Object?> isItself(Object n) =>
          app(leanConst('Eq', [one]), [nat, n, n]);
      final made = app(leanConst('$root.made'), [bvar(0)]);
      final m = convert(
        binder('pi', 'n', nat, app(leanConst('Eq', [one]), [pair, made, made])),
        [
          decl('$root.Pair', 'inductive', type0),
          decl(
            '$root.Pair.mk',
            'constructor',
            binder(
              'pi',
              'first',
              nat,
              binder('pi', 'same', isItself(bvar(0)), pair),
            ),
            structureArguments: 2,
          ),
          decl(
            '$root.made._proof_1',
            'theorem',
            binder('pi', 'n', nat, isItself(bvar(0))),
          ),
          decl(
            '$root.of',
            'definition',
            reducible: abbreviates,
            binder(
              'pi',
              'first',
              nat,
              binder('pi', 'same', isItself(bvar(0)), pair),
            ),
            value: binder(
              'lam',
              'first',
              nat,
              binder(
                'lam',
                'same',
                isItself(bvar(0)),
                app(leanConst('$root.Pair.mk'), [bvar(1), bvar(0)]),
              ),
            ),
          ),
          // Whose value is not exported, too large.
          decl('$root.base', 'definition', binder('pi', 'n', nat, pair)),
          decl('$root.next', 'definition', natToNat),
          decl('Equiv.degree', 'definition', natToNat),
          decl('Other.degree', 'definition', natToNat),
          decl(
            '$root.Pair.first',
            'definition',
            reducible: true,
            binder('pi', 'self', pair, nat),
            projection: {
              'constructor': '$root.Pair.mk',
              'params': 0,
              'field': 0,
            },
            value: binder('lam', 'self', pair, {
              'k': 'proj',
              's': '$root.Pair',
              'i': 0,
              'e': bvar(0),
            }),
          ),
          decl('$root.point', 'constructor', nat),
          decl('IsGood', 'definition', binder('pi', 'n', nat, prop)),
          decl(
            'good',
            'theorem',
            binder('pi', 'n', nat, app(leanConst('IsGood'), [bvar(0)])),
          ),
          decl(
            'itselfAsGood',
            'theorem',
            binder(
              'pi',
              'n',
              nat,
              binder(
                'pi',
                'h',
                app(leanConst('IsGood'), [bvar(0)]),
                isItself(bvar(1)),
              ),
            ),
          ),
          decl('itself', 'theorem', binder('pi', 'n', nat, isItself(bvar(0)))),
          decl(
            '$root.made',
            'definition',
            binder('pi', 'n', nat, pair),
            value: binder('lam', 'n', nat, value),
          ),
        ],
      );
      expectReadsBack(m);
      return {for (final e in m.externs) e.leanName: e.value != null};
    }

    Object at(String root, String maker) => app(leanConst('$root.$maker'), [
      bvar(0),
      app(leanConst('$root.made._proof_1'), [bvar(0)]),
    ]);

    test('unfolds to any structure written out', () {
      // As `ShortComplex.map` is `ShortComplex.mk (F.map f) (F.map g) _`.
      final externs = unfolding(
        'CategoryTheory',
        at('CategoryTheory', 'Pair.mk'),
      );
      expect(externs['CategoryTheory.made'], isTrue);
      expect(externs, contains('CategoryTheory.Pair.mk'));
      // Of another part of Mathlib only those the importer lists.
      expect(unfolding('Foo', at('Foo', 'Pair.mk'))['Foo.made'], isFalse);
    });

    test('unfolds to the definition it is, which the import adds', () {
      // As `kernel f` is `limit (parallelPair f 0)`.
      final externs = unfolding(
        'CategoryTheory',
        app(leanConst('CategoryTheory.base'), [bvar(0)]),
      );
      expect(externs, {
        'CategoryTheory.Pair': false,
        'CategoryTheory.made': true,
        'CategoryTheory.base': false,
      });
      final elsewhere = unfolding('Foo', app(leanConst('Foo.base'), [bvar(0)]));
      expect(elsewhere['Foo.made'], isFalse);
    });

    test('unfolds to one that takes an abstracted proof', () {
      // As `KernelFork.ofι i w` is `Fork.ofι i (KernelFork.ofι._proof_1 …)`.
      final externs = unfolding('CategoryTheory', at('CategoryTheory', 'of'));
      expect(externs['CategoryTheory.made'], isTrue);
      expect(externs['CategoryTheory.of'], isTrue);
      expect(externs, contains('CategoryTheory.made._proof_1'));
    });

    test('unfolds to the structure an abbreviation builds (0.157.0)', () {
      // As `Rep.ofDistribMulAction` is `Rep.of ρ`, an `abbrev` of `⟨V, ρ⟩`; of
      // representations and of complexes too.
      for (final root in ['CategoryTheory', 'Rep', 'ChainComplex']) {
        final externs = unfolding(root, at(root, 'of'), abbreviates: true);
        expect(externs['$root.made'], isTrue, reason: root);
        expect(externs, contains('$root.Pair.mk'), reason: root);
        expect(externs, isNot(contains('$root.of')), reason: root);
      }
      expect(
        unfolding('Foo', at('Foo', 'of'), abbreviates: true)['Foo.made'],
        isFalse,
      );
    });

    Object madeOf(String root, Object first) => app(leanConst('$root.of'), [
      first,
      app(leanConst('itself'), [first]),
    ]);

    test('keeps a projection in what it unfolds to (0.158.0)', () {
      // As `PreOneHypercover.I₁' E` is `Σ i : E.I₀ × E.I₀, E.I₁ i.1 i.2`: the
      // function `Prod.fst`, which Lean would reduce to `i.1` itself.
      const root = 'CategoryTheory';
      final externs = unfolding(
        root,
        madeOf(
          root,
          app(leanConst('$root.Pair.first'), [
            app(leanConst('$root.base'), [bvar(0)]),
          ]),
        ),
      );
      expect(externs['$root.made'], isTrue);
      expect(externs, contains('$root.Pair.first'));
    });

    test('unfolds to what is made of an equivalence too (0.158.0)', () {
      // As `Opens.toScheme U` is a scheme restricted along `Opens.inclusion'
      // U`. Of any other part of Mathlib, as before, only what it is stated in.
      const root = 'CategoryTheory';
      bool opens(String degree) => unfolding(
        root,
        madeOf(root, app(leanConst(degree), [bvar(0)])),
      )['$root.made']!;
      expect(opens('Equiv.degree'), isTrue);
      expect(opens('Other.degree'), isFalse);
    });

    test('unfolds to what it is made of, which the import adds (0.155.0)', () {
      // As `cokernel.desc f k h` is `(cokernelIsCokernel f).desc (Cofork.ofπ k
      // (h.trans zero_comp.symm))`: a definition as an argument, a proof written
      // there, and a point of a diagram's shape.
      final next = unfolding(
        'CategoryTheory',
        madeOf(
          'CategoryTheory',
          app(leanConst('CategoryTheory.next'), [bvar(0)]),
        ),
      );
      expect(next['CategoryTheory.made'], isTrue);
      expect(next, contains('CategoryTheory.next'));
      expect(next, contains('itself'));
      final point = unfolding(
        'CategoryTheory',
        madeOf('CategoryTheory', leanConst('CategoryTheory.point')),
      );
      expect(point['CategoryTheory.made'], isTrue);
      expect(
        unfolding('Foo', madeOf('Foo', leanConst('Foo.point')))['Foo.made'],
        isFalse,
      );
    });

    test('unfolds to one that cites a proof of a predicate (0.155.0)', () {
      // As `IsOpenEmbedding.functor h` is `IsOpenMap.functor h.isOpenMap`.
      final externs = unfolding(
        'CategoryTheory',
        app(leanConst('CategoryTheory.of'), [
          bvar(0),
          app(leanConst('itselfAsGood'), [
            bvar(0),
            app(leanConst('good'), [bvar(0)]),
          ]),
        ]),
      );
      expect(externs['CategoryTheory.made'], isTrue);
      expect(externs, contains('IsGood'));
    });

    test("unfolds to a structure made from another's fields (0.155.0)", () {
      // As `Spec R` is `{ Spec.locallyRingedSpaceObj R with local_affine := … }`,
      // which Lean compiles to a `let` of the other. A user's own is none.
      Object letOf(String name) => {
        'k': 'let',
        'n': name,
        't': leanConst('CategoryTheory.Pair'),
        'v': app(leanConst('CategoryTheory.base'), [bvar(0)]),
        'b': app(leanConst('CategoryTheory.Pair.mk'), [
          bvar(1),
          app(leanConst('CategoryTheory.made._proof_1'), [bvar(1)]),
        ]),
      };
      for (final name in ['__src', '__Pair._@.Foo._hyg.1']) {
        final externs = unfolding('CategoryTheory', letOf(name));
        expect(externs['CategoryTheory.made'], isTrue, reason: name);
        expect(externs, contains('CategoryTheory.Pair.mk'));
      }
    });
  });

  test("a category's zero arrow is the numeral (0.154.0)", () {
    // `∀ (C : Type) [k : Category C] [z : HasZeroMorphisms C] (X Y : C), (0 : X
    // ⟶ Y) = 0`, at `Zero.toOfNat0 (HasZeroMorphisms.zero X Y)`; with a second
    // such instance beside it, which one is stated.
    const zeros = 'CategoryTheory.Limits.HasZeroMorphisms';
    ImportedModule given({required bool two}) {
      // Under [below] binders after `Y`: C, k, z, (z'), X, Y.
      final shift = two ? 1 : 0;
      Map<String, Object?> onC(String name, int c) =>
          app(leanConst(name), [bvar(c)]);
      final quiver = app(leanConst('toQuiver'), [
        bvar(4 + shift),
        bvar(3 + shift),
      ]);
      final arrows = app(leanConst('Quiver.Hom'), [
        bvar(4 + shift),
        quiver,
        bvar(1),
        bvar(0),
      ]);
      final zero = app(leanConst('OfNat.ofNat'), [
        arrows,
        {'k': 'nat', 'v': '0'},
        app(leanConst('Zero.toOfNat0'), [
          arrows,
          app(leanConst('$zeros.zero'), [
            bvar(4 + shift),
            bvar(3 + shift),
            bvar(2 + shift),
            bvar(1),
            bvar(0),
          ]),
        ]),
      ]);
      final statement = binder(
        'pi',
        'X',
        bvar(2 + shift),
        binder(
          'pi',
          'Y',
          bvar(3 + shift),
          app(leanConst('Eq', [one]), [arrows, zero, zero]),
        ),
      );
      Map<String, Object?> onType(String name) =>
          decl(name, 'inductive', binder('pi', 'α', type0, type0));
      return convert(
        binder(
          'pi',
          'C',
          type0,
          binder(
            'pi',
            'k',
            onC('CategoryTheory.Category', 0),
            binder(
              'pi',
              'z',
              onC(zeros, 1),
              two
                  ? binder('pi', "z'", onC(zeros, 2), statement, 'instImplicit')
                  : statement,
              'instImplicit',
            ),
            'instImplicit',
          ),
        ),
        [
          onType('CategoryTheory.Category'),
          onType('Quiver'),
          onType(zeros),
          onType('Zero'),
          decl(
            'toQuiver',
            'definition',
            binder(
              'pi',
              'C',
              type0,
              binder(
                'pi',
                'k',
                onC('CategoryTheory.Category', 0),
                onC('Quiver', 1),
                'instImplicit',
              ),
              'implicit',
            ),
          ),
          decl(
            'Quiver.Hom',
            'definition',
            binder(
              'pi',
              'V',
              type0,
              binder(
                'pi',
                'q',
                onC('Quiver', 0),
                binder('pi', 'a', bvar(1), binder('pi', 'b', bvar(2), type0)),
                'instImplicit',
              ),
              'implicit',
            ),
          ),
          decl(
            '$zeros.zero',
            'definition',
            binder(
              'pi',
              'C',
              type0,
              binder(
                'pi',
                'k',
                onC('CategoryTheory.Category', 0),
                binder(
                  'pi',
                  'self',
                  onC(zeros, 1),
                  binder(
                    'pi',
                    'X',
                    bvar(2),
                    binder(
                      'pi',
                      'Y',
                      bvar(3),
                      app(leanConst('Zero'), [
                        app(leanConst('Quiver.Hom'), [
                          bvar(4),
                          app(leanConst('toQuiver'), [bvar(4), bvar(3)]),
                          bvar(1),
                          bvar(0),
                        ]),
                      ]),
                    ),
                  ),
                  'instImplicit',
                ),
                'instImplicit',
              ),
              'implicit',
            ),
          ),
          decl(
            'OfNat',
            'inductive',
            binder('pi', 'α', type0, binder('pi', 'n', nat, type0)),
          ),
          decl(
            'OfNat.ofNat',
            'definition',
            binder(
              'pi',
              'α',
              type0,
              binder(
                'pi',
                'n',
                nat,
                binder(
                  'pi',
                  'self',
                  app(leanConst('OfNat'), [bvar(1), bvar(0)]),
                  bvar(2),
                  'instImplicit',
                ),
              ),
              'implicit',
            ),
          ),
          decl(
            'Zero.toOfNat0',
            'definition',
            binder(
              'pi',
              'α',
              type0,
              binder(
                'pi',
                'z',
                onC('Zero', 0),
                app(leanConst('OfNat'), [
                  bvar(1),
                  {'k': 'nat', 'v': '0'},
                ]),
                'instImplicit',
              ),
              'implicit',
            ),
          ),
        ],
      );
    }

    /// Whether the statement of [m] has Lean's own form of a numeral.
    bool statesInstance(ImportedModule m) {
      final numeral = m.externs
          .where((e) => e.leanName == 'OfNat.ofNat')
          .firstOrNull;
      return numeral != null &&
          referencedConstants(m.theorems.single.statement)
              .contains(numeral.ref);
    }

    expect(statesInstance(given(two: false)), isFalse);
    expect(statesInstance(given(two: true)), isTrue);
  });

  test('a type whose value takes fewer parameters unfolds (0.154.0)', () {
    // `def Cover (n : ℕ) : ℕ → Type := Family n`, as `Scheme.Cover K` is
    // `ZeroHypercover K`; `∀ (c : Cover n m) (d : Family n m), c = d`.
    final family = binder('pi', 'n', nat, binder('pi', 'm', nat, type0));
    Map<String, Object?> atBoth(String name, int n) =>
        app(leanConst(name), [bvar(n), bvar(n - 1)]);
    final m = convert(
      binder(
        'pi',
        'n',
        nat,
        binder(
          'pi',
          'm',
          nat,
          binder(
            'pi',
            'c',
            atBoth('Cover', 1),
            binder(
              'pi',
              'd',
              atBoth('Family', 2),
              app(leanConst('Eq', [one]), [
                atBoth('Family', 3),
                bvar(1),
                bvar(0),
              ]),
            ),
          ),
        ),
      ),
      [
        decl('Family', 'inductive', family),
        decl(
          'Cover',
          'definition',
          family,
          value: binder('lam', 'n', nat, app(leanConst('Family'), [bvar(0)])),
        ),
      ],
    );
    expect(
      m.externs.singleWhere((e) => e.leanName == 'Cover').value,
      isNotNull,
    );
    expectReadsBack(m);
  });

  test('another proof of the same proposition is no difference (0.154.0)', () {
    // `∀ n, whole {n} {p₁ n} (part n (p₂ n)) = …`: the hidden proof is read
    // back as `p₂ n`, which the visible argument has.
    Map<String, Object?> fact(Object n) => app(leanConst('Fact'), [n]);
    ImportedModule given(String first, String second) {
      final whole = app(leanConst('whole'), [
        bvar(0),
        app(leanConst(first), [bvar(0)]),
        app(leanConst('part'), [
          bvar(0),
          app(leanConst(second), [bvar(0)]),
        ]),
      ]);
      Map<String, Object?> part(Object n, Object h) =>
          app(leanConst('Part'), [n, h]);
      final proof = binder('pi', 'n', nat, fact(bvar(0)));
      return convert(
        binder(
          'pi',
          'n',
          nat,
          app(leanConst('Eq', [one]), [nat, whole, whole]),
        ),
        [
          decl(
            'Fact',
            'inductive',
            binder('pi', 'n', nat, {
              'k': 'sort',
              'l': {'k': 'zero'},
            }),
          ),
          decl(
            'Part',
            'inductive',
            binder('pi', 'n', nat, binder('pi', 'h', fact(bvar(0)), type0)),
          ),
          decl(
            'part',
            'definition',
            binder(
              'pi',
              'n',
              nat,
              binder('pi', 'h', fact(bvar(0)), part(bvar(1), bvar(0))),
            ),
          ),
          decl(
            'whole',
            'definition',
            binder(
              'pi',
              'n',
              nat,
              binder(
                'pi',
                'h',
                fact(bvar(0)),
                binder('pi', 'p', part(bvar(1), bvar(0)), nat),
                'implicit',
              ),
              'implicit',
            ),
          ),
          for (final name in {first, second}) decl(name, 'theorem', proof),
        ],
      );
    }

    expectReadsBack(given('A._proof_1', 'A._proof_1'));
    expectReadsBack(given('A._proof_1', 'B._proof_1'));
    // Lemmas with a name are told apart, as before.
    expect(importAndCheck(given('a', 'b')).mismatches, isNotEmpty);
  });

  test('a proof in the end of an arrow with a property (0.158.0)', () {
    // `∀ n, Good (arrow n (has n))`, as `IsOpenImmersion (pullback.fst g f)`:
    // its hidden end is `obj n (has n)`, where the type of the arrow leaves the
    // proof to search, which has one at hand there. `whole {o} (a : Arrow o)`
    // has such an end too, but one the generated Lean may write.
    Map<String, Object?> fact(Object n) => app(leanConst('Fact'), [n]);
    Map<String, Object?> obj(Object n, Object h) =>
        app(leanConst('obj'), [n, h]);
    Map<String, Object?> forEach(Object result) => binder(
      'pi',
      'n',
      nat,
      binder('pi', 'h', fact(bvar(0)), result, 'instImplicit'),
    );
    final has = app(leanConst('has'), [bvar(0)]);
    Map<String, Object?> ofArrow(String name) => app(leanConst(name), [
      obj(bvar(0), has),
      app(leanConst('arrow'), [bvar(0), has]),
    ]);
    Map<String, Object?> ofAnyArrow(Object result) => binder(
      'pi',
      'o',
      leanConst('Obj'),
      binder('pi', 'a', app(leanConst('Arrow'), [bvar(0)]), result),
      'implicit',
    );
    ImportedModule given(Object statement) => convert(
      binder('pi', 'n', nat, statement),
      [
        decl('Fact', 'inductive', binder('pi', 'n', nat, prop)),
        decl('Obj', 'inductive', type0),
        decl('obj', 'definition', forEach(leanConst('Obj'))),
        decl('Arrow', 'inductive', binder('pi', 'o', leanConst('Obj'), type0)),
        decl(
          'arrow',
          'definition',
          forEach(app(leanConst('Arrow'), [obj(bvar(1), bvar(0))])),
        ),
        decl('whole', 'definition', ofAnyArrow(nat)),
        decl('Property', 'definition', type0, value: ofAnyArrow(prop)),
        decl('Good', 'definition', leanConst('Property')),
        decl('has', 'theorem', binder('pi', 'n', nat, fact(bvar(0)))),
      ],
    );
    final itself = app(leanConst('Eq', [one]), [nat, bvar(1), bvar(1)]);
    final property = importAndCheck(
      given(binder('pi', 'i', ofArrow('Good'), itself, 'instImplicit')),
    );
    expect(property.source, contains('Good(arrow(n){has(n)})'));
    expect(property.mismatches, isEmpty, reason: property.source);
    final whole = ofArrow('whole');
    expect(
      importAndCheck(given(app(leanConst('Eq', [one]), [nat, whole, whole])))
          .mismatches,
      isNotEmpty,
    );
  });

  test("Lean's word for a universe is quoted in the proof (0.154.0)", () {
    // `PSet.mk.sizeOf_spec`, whose first argument is named `Type`.
    final m = convert(
      binder(
        'pi',
        'Type',
        nat,
        app(leanConst('Eq', [one]), [nat, bvar(0), bvar(0)]),
      ),
      const [],
    );
    expect(importAndCheck(m).source, contains('@_root_.Foo.t «Type»'));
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
