// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'package:prooflang/src/cli/import_command.dart';
import 'package:prooflang/src/importer/lean_export.dart';
import 'package:prooflang/src/importer/lean_to_ir.dart';
import 'package:test/test.dart';

/// Which constants an import states the universe levels of (since 0.142.0):
/// those whose levels Lean cannot always tell from the arguments, as
/// Mathlib's `Cardinal.{u}` and `Small.{w, v}`. Every other is as it was.
void main() {
  /// The level parameter [name], and its successor.
  Map<String, Object?> level(String name) => {'k': 'param', 'n': name};
  Map<String, Object?> succ(Object l) => {'k': 'succ', 'l': l};

  /// `Type l`.
  Map<String, Object?> typeAt(Object l) => {'k': 'sort', 'l': succ(l)};

  /// The Lean constant [name] at [levels], applied to [args].
  Map<String, Object?> app(
    String name,
    List<Object> levels, [
    List<Object> args = const [],
  ]) {
    Object e = {'k': 'const', 'n': name, 'ls': levels};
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
  const prop = {
    'k': 'sort',
    'l': {'k': 'zero'},
  };
  final u = level('u'), v = level('v'), w = level('w');

  /// A constant of [kind] named [name] with the universe parameters [levels]
  /// and Lean type [type].
  Map<String, Object?> decl(
    String name,
    String kind,
    List<String> levels,
    Object type,
  ) => {
    'name': name,
    'kind': kind,
    'module': 'Foo',
    'levelParams': levels,
    'type': type,
  };

  final constants = [
    // Foo.Card.{u} : Type (u + 1), as `Cardinal`.
    decl('Foo.Card', 'definition', const ['u'], typeAt(succ(u))),
    // Foo.pred.{u} (c : Card.{u}) : Card.{u}, as `Ordinal.pred`.
    decl(
      'Foo.pred',
      'definition',
      const ['u'],
      pis([
        ('c', app('Foo.Card', [u]), explicit),
      ], app('Foo.Card', [u])),
    ),
    // Foo.Surj.{u, v} {α : Type u} {β : Type v} (f : α → β) : Prop.
    decl(
      'Foo.Surj',
      'definition',
      const ['u', 'v'],
      pis([
        ('α', typeAt(u), implicit),
        ('β', typeAt(v), implicit),
        ('f', pis([('a', bvar(1), explicit)], bvar(1)), explicit),
      ], prop),
    ),
    // Foo.Box.{u} (α : Type u) : Type u, as `List`.
    decl('Foo.Box', 'inductive', const [
      'u',
    ], pis([('α', typeAt(u), explicit)], typeAt(u))),
    // class Foo.Tiny.{w, u} (α : Type u) : Prop, as `Small`.
    {
      ...decl('Foo.Tiny', 'inductive', const [
        'w',
        'u',
      ], pis([('α', typeAt(u), explicit)], prop)),
      'class': true,
    },
    // Foo.Well.{w, u} (α : Type u) [Tiny.{w, u} α] : Prop, as `WellPowered`.
    decl(
      'Foo.Well',
      'definition',
      const ['w', 'u'],
      pis([
        ('α', typeAt(u), explicit),
        ('i', app('Foo.Tiny', [w, u], [bvar(0)]), instance),
      ], prop),
    ),
    // Foo.size.{w, u} (α : Type u) [Tiny.{w, u} α] : Card.{w}, as
    // `FunctorToTypes.shrink`: its result shows the level its instance fixes.
    decl(
      'Foo.size',
      'definition',
      const ['w', 'u'],
      pis([
        ('α', typeAt(u), explicit),
        ('i', app('Foo.Tiny', [w, u], [bvar(0)]), instance),
      ], app('Foo.Card', [w])),
    ),
  ];

  ImportedModule convert(List<Map<String, Object?>> theorems) => LeanToIr(
    LeanExport.fromJson({
      'version': 1,
      'module': 'Foo',
      'declarations': theorems,
      'constants': constants,
    }),
    module: 'Imported',
  ).convert();

  /// The printed source of [m], which must read back with the same meaning.
  String readsBack(ImportedModule m) {
    expect(m.problems, isEmpty);
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(
      outcome.diagnostics.where((d) => d.isError),
      isEmpty,
      reason: outcome.source,
    );
    return outcome.source;
  }

  /// `Foo.t.{u} : ∀ (c : Card.{u}), pred c = c`.
  final applied = decl(
    'Foo.applied',
    'theorem',
    const ['u'],
    pis(
      [
        ('c', app('Foo.Card', [u]), explicit),
      ],
      app(
        'Eq',
        [succ(succ(u))],
        [
          app('Foo.Card', [u]),
          app('Foo.pred', [u], [bvar(0)]),
          bvar(0),
        ],
      ),
    ),
  );

  test('a type no argument fixes the level of states it', () {
    final source = readsBack(convert([applied]));
    expect(source, contains('extern FooCard.{u} → Type(u + 1) = Foo.Card'));
    expect(source, contains('c: FooCard.{u}'));
    // `pred`'s argument fixes its level: declared and written without.
    expect(source, contains('extern FooPred(c: FooCard.{u})'));
    expect(source, contains('FooPred(c) = c'));
  });

  test('a function used without the argument that fixes its level states '
      'it there only', () {
    // Foo.surj.{u} : Surj pred.{u}, as `Ordinal.pred_surjective`.
    final card = app('Foo.Card', [u]);
    final surjective = decl(
      'Foo.surj',
      'theorem',
      const ['u'],
      app(
        'Foo.Surj',
        [succ(u), succ(u)],
        [
          card,
          card,
          app('Foo.pred', [u]),
        ],
      ),
    );
    final source = readsBack(convert([surjective, applied]));
    expect(source, contains('extern FooPred.{u}(c: FooCard.{u})'));
    expect(source, contains('FooSurj(FooPred.{u})'));
    expect(source, contains('FooPred(c) = c'));
  });

  test("so is the module's own definition, as an extern (0.147.0)", () {
    // `def Foo.pred c := c` in the module itself: a ProofLang definition
    // declares no levels for `Surj pred.{u}` to state.
    final card = app('Foo.Card', [u]);
    final own = {
      ...decl('Foo.pred', 'definition', const [
        'u',
      ], pis([('c', card, explicit)], card)),
      'value': {'k': 'lam', 'n': 'c', 'bi': explicit, 't': card, 'b': bvar(0)},
    };
    final surjective = decl(
      'Foo.surj',
      'theorem',
      const ['u'],
      app(
        'Foo.Surj',
        [succ(u), succ(u)],
        [
          card,
          card,
          app('Foo.pred', [u]),
        ],
      ),
    );
    final source = readsBack(convert([own, surjective, applied]));
    expect(source, contains('extern FooPred.{u}(c: FooCard.{u})'));
    expect(source, contains('FooSurj(FooPred.{u})'));
    // Used with its argument only, it is a definition as before.
    expect(
      readsBack(convert([own, applied])),
      contains('definition pred(c: FooCard.{u})'),
    );
  });

  test('a proposition whose level only an instance fixes states it '
      '(0.147.0)', () {
    // Foo.well.{w, u} : ∀ (α : Type u) [Tiny.{w, u} α], Well.{w, u} α. Lean's
    // search for `Tiny.{?w} α` settles no `?w`.
    final source = readsBack(
      convert([
        decl(
          'Foo.well',
          'theorem',
          const ['w', 'u'],
          pis([
            ('α', typeAt(u), explicit),
            ('i', app('Foo.Tiny', [w, u], [bvar(0)]), instance),
          ], app('Foo.Well', [w, u], [bvar(1), bvar(0)])),
        ),
      ]),
    );
    expect(source, contains('extern FooWell.{w, u}('));
    expect(source, contains('FooWell.{w, u}(α)'));
  });

  test('so does a function whose result shows that level (0.149.0)', () {
    // Foo.sized.{w, u} : ∀ (α : Type u) [Tiny.{w, u} α], size α = size α.
    // Beside a second instance, `Tiny.{max w v} α`, Lean would take the last.
    final size = app('Foo.size', [w, u], [bvar(1), bvar(0)]);
    final source = readsBack(
      convert([
        decl(
          'Foo.sized',
          'theorem',
          const ['w', 'u'],
          pis(
            [
              ('α', typeAt(u), explicit),
              ('i', app('Foo.Tiny', [w, u], [bvar(0)]), instance),
            ],
            app(
              'Eq',
              [succ(succ(w))],
              [
                app('Foo.Card', [w]),
                size,
                size,
              ],
            ),
          ),
        ),
      ]),
    );
    expect(source, contains('extern FooSize.{w, u}('));
    expect(source, contains('FooSize.{w, u}(α) = FooSize.{w, u}(α)'));
  });

  test('a relation that may be a type states which (0.159.0)', () {
    // `HasEquiv.Equiv {α : Type u} [HasEquiv.{u, v} α] : α → α → Sort v`, `≈`,
    // at an instance that gives propositions: read without its level, `x ≈ x`
    // is not known to be one. Both as a conclusion and as a hypothesis, which
    // the import is to take for one as the checker does
    // (`PartialEquiv.EqOnSource.source_eq`).
    Map<String, Object?> sortAt(Object l) => {'k': 'sort', 'l': l};
    // `x ≈ x`, with [binders] between `x` and it.
    Map<String, Object?> relation(int binders) => app(
      'Foo.Equiv',
      [
        u,
        {'k': 'zero'},
      ],
      [bvar(binders + 2), bvar(binders + 1), bvar(binders), bvar(binders)],
    );
    final module = LeanToIr(
      LeanExport.fromJson({
        'version': 1,
        'module': 'Foo',
        'declarations': [
          decl(
            'Foo.related',
            'theorem',
            const ['u'],
            pis([
              ('α', typeAt(u), explicit),
              (
                'i',
                app(
                  'Foo.HasEquiv',
                  [
                    u,
                    {'k': 'zero'},
                  ],
                  [bvar(0)],
                ),
                instance,
              ),
              ('x', bvar(1), explicit),
              ('h', relation(0), explicit),
            ], relation(1)),
          ),
        ],
        'constants': [
          decl('Foo.HasEquiv', 'inductive', const [
            'u',
            'v',
          ], pis([('α', typeAt(u), explicit)], typeAt(level('v')))),
          decl(
            'Foo.Equiv',
            'definition',
            const ['u', 'v'],
            pis([
              ('α', typeAt(u), implicit),
              ('self', app('Foo.HasEquiv', [u, v], [bvar(0)]), instance),
              ('a', bvar(1), explicit),
              ('b', bvar(2), explicit),
            ], sortAt(v)),
          ),
        ],
      }),
      module: 'Imported',
    ).convert();
    final source = readsBack(module);
    expect(source, contains('FooEquiv.{u, 0}(x, x)'));
  });

  test('a constant whose arguments fix its levels states none', () {
    // Foo.box.{u} : ∀ (α : Type u) (b : Box.{u} α), b = b.
    final source = readsBack(
      convert([
        decl(
          'Foo.box',
          'theorem',
          const ['u'],
          pis(
            [
              ('α', typeAt(u), explicit),
              ('b', app('Foo.Box', [u], [bvar(0)]), explicit),
            ],
            app(
              'Eq',
              [succ(u)],
              [
                app('Foo.Box', [u], [bvar(1)]),
                bvar(0),
                bvar(0),
              ],
            ),
          ),
        ),
      ]),
    );
    expect(source, isNot(contains('.{')));
  });
}
