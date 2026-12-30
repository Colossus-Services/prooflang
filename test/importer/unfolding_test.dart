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

/// The importer's unfoldings (since 0.65.0): a definition a declaration
/// mentions becomes a transparent extern (`extern … unfolds to body`) when
/// its exported value converts, so a statement that uses it where Lean
/// unfolds it (`RightInverse f g` as `LeftInverse g f`) reads back.
void main() {
  // Hand-written exports, in the exporter's format.
  Map<String, Object?> c(String n, [List<String> levels = const []]) => {
    'k': 'const',
    'n': n,
    'ls': [
      for (final l in levels) l == '0' ? {'k': 'zero'} : {'k': 'param', 'n': l},
    ],
  };
  Map<String, Object?> app(Object f, List<Object> args) {
    var e = f;
    for (final a in args) {
      e = {'k': 'app', 'f': e, 'a': a};
    }
    return e as Map<String, Object?>;
  }

  Map<String, Object?> bvar(int i) => {'k': 'bvar', 'i': i};
  Map<String, Object?> sort(String level) => {
    'k': 'sort',
    'l': level == '0' ? {'k': 'zero'} : {'k': 'param', 'n': level},
  };
  Map<String, Object?> pi(
    String n,
    Object t,
    Object b, [
    String bi = 'default',
  ]) => {'k': 'pi', 'n': n, 'bi': bi, 't': t, 'b': b};
  Map<String, Object?> lam(
    String n,
    Object t,
    Object b, [
    String bi = 'default',
  ]) => {'k': 'lam', 'n': n, 'bi': bi, 't': t, 'b': b};
  final prop = sort('0');
  Map<String, Object?> decl(
    String name,
    String kind,
    Object type, {
    Object? value,
    List<String> levels = const ['u_1', 'u_2'],
    bool reducible = false,
  }) => {
    'name': name,
    'kind': kind,
    'module': 'Foo',
    'levelParams': levels,
    'type': type,
    'value': ?value,
    if (reducible) 'reducible': true,
  };

  // `{α : Sort u_1} → {β : Sort u_2} → (g : β → α) → (f : α → β) → body`
  // and the matching λs: the binders every constant below starts with.
  Map<String, Object?> inverseTelescope(
    Map<String, Object?> Function(String n, Object t, Object b, [String bi])
    binder,
    Object body,
  ) => binder(
    'α',
    sort('u_1'),
    binder(
      'β',
      sort('u_2'),
      binder(
        'g',
        pi('a', bvar(0), bvar(2)),
        binder('f', pi('a', bvar(2), bvar(2)), body),
      ),
      'implicit',
    ),
    'implicit',
  );

  // def Function.LeftInverse (g : β → α) (f : α → β) : Prop :=
  //   ∀ x, g (f x) = x
  final leftInverse = decl(
    'Function.LeftInverse',
    'definition',
    inverseTelescope(pi, prop),
    value: inverseTelescope(
      lam,
      pi(
        'x',
        bvar(3),
        app(c('Eq', ['u_1']), [
          bvar(4),
          app(bvar(2), [
            app(bvar(1), [bvar(0)]),
          ]),
          bvar(0),
        ]),
      ),
    ),
  );
  // def Function.RightInverse (g : β → α) (f : α → β) : Prop :=
  //   LeftInverse f g
  Map<String, Object?> rightInverseValue(String target) => inverseTelescope(
    lam,
    app(c(target, ['u_2', 'u_1']), [bvar(2), bvar(3), bvar(0), bvar(1)]),
  );
  final rightInverse = decl(
    'Function.RightInverse',
    'definition',
    inverseTelescope(pi, prop),
    value: rightInverseValue('Function.LeftInverse'),
  );
  // Foo.Pack (g : β → α) (f : α → β) (h : LeftInverse g f) : Prop
  final pack = decl(
    'Foo.Pack',
    'axiom',
    inverseTelescope(
      pi,
      pi(
        'h',
        app(c('Function.LeftInverse', ['u_1', 'u_2']), [
          bvar(3),
          bvar(2),
          bvar(1),
          bvar(0),
        ]),
        prop,
      ),
    ),
  );
  // def Foo.packed (g : β → α) (f : α → β) (h : RightInverse f g) : Prop :=
  //   Foo.Pack g f h — `h` is a `LeftInverse g f` once that unfolds.
  final packed = decl(
    'Foo.packed',
    'definition',
    inverseTelescope(
      pi,
      pi(
        'h',
        app(c('Function.RightInverse', ['u_2', 'u_1']), [
          bvar(2),
          bvar(3),
          bvar(0),
          bvar(1),
        ]),
        prop,
      ),
    ),
    value: inverseTelescope(
      lam,
      lam(
        'h',
        app(c('Function.RightInverse', ['u_2', 'u_1']), [
          bvar(2),
          bvar(3),
          bvar(0),
          bvar(1),
        ]),
        app(c('Foo.Pack', ['u_1', 'u_2']), [
          bvar(4),
          bvar(3),
          bvar(2),
          bvar(1),
          bvar(0),
        ]),
      ),
    ),
  );
  // theorem Foo.packed_true : True — so the import has a theorem.
  final trivial = decl('Foo.trivial', 'theorem', c('True'), levels: const []);

  LeanExport exportOf(List<Object> decls, List<Object> constants) =>
      LeanExport.fromJson({
        'version': 1,
        'module': 'Foo',
        'declarations': decls,
        'constants': constants,
      });

  ImportedModule convert(List<Object> decls, List<Object> constants) =>
      LeanToIr(exportOf(decls, constants), module: 'Imported').convert();

  IrExtern externOf(ImportedModule m, String lean) =>
      m.externs.singleWhere((e) => e.leanName == lean);

  test('a definition the self-check rejects is imported as an extern '
      '(0.82.0)', () {
    final export = exportOf(
      [packed, trivial],
      [leftInverse, rightInverse, pack],
    );
    // A check that rejects `packed` as a definition (as it did
    // `Function.update`'s body, once eliminators converted).
    ImportOutcome rejectingPacked(ImportedModule m) {
      final o = importAndCheck(m);
      return ImportOutcome(
        o.source,
        o.imported,
        [
          ...o.mismatches,
          for (final d in m.definitions)
            if (d.ref.name == 'packed') 'packed',
        ],
        o.diagnostics,
        o.compilation,
      );
    }

    final kept = checkDroppingMismatches(
      LeanToIr(export, module: 'Imported').convert(),
      rejectingPacked,
      bulk: true,
      reconvert: (opaque) => LeanToIr(
        export,
        module: 'Imported',
        opaqueDefinitions: opaque,
      ).convert(),
    );
    expect(kept.mismatches, isEmpty);
    expect(kept.imported.definitions, isEmpty);
    expect(
      kept.imported.externs.map((e) => e.leanName),
      contains('Foo.packed'),
    );
    expect('${kept.imported.problems}', isNot(contains('Foo.packed')));
    // Without a way to convert again, it is dropped and reported, as before.
    final dropped = checkDroppingMismatches(
      LeanToIr(export, module: 'Imported').convert(),
      rejectingPacked,
      bulk: true,
    );
    expect(dropped.imported.definitions, isEmpty);
    expect('${dropped.imported.problems}', contains('Foo.packed'));
  });

  test('a definition naming its implicits settles keeps the theorems '
      '(0.149.0)', () {
    // A check that rejects `packed` until its implicit arguments are named,
    // while no extern mismatches: definitions are settled without the
    // theorems, which the outcome is to have again (all of
    // `SetTheory.Cardinal.Order`'s went missing).
    ImportOutcome rejectingUnnamed(ImportedModule m) {
      final o = importAndCheck(m);
      final named =
          m.statedImplicits.containsKey('packed') &&
          m.statedImplicits['packed'] == null;
      return ImportOutcome(
        o.source,
        o.imported,
        [...o.mismatches, if (!named) 'packed'],
        o.diagnostics,
        o.compilation,
      );
    }

    final outcome = checkDroppingMismatches(
      convert([packed, trivial], [leftInverse, rightInverse, pack]),
      rejectingUnnamed,
      bulk: true,
    );
    expect(outcome.mismatches, isEmpty);
    expect(outcome.imported.definitions.map((d) => d.ref.name), ['packed']);
    expect(outcome.imported.theorems.map((t) => t.ref.name), ['trivial']);
    expect(outcome.ok, isTrue);
  });

  test('an extern names its implicits once what it mentions is settled '
      '(0.149.0)', () {
    // `Pack` reads back with its implicit arguments named, but not while
    // `LeftInverse`, which it mentions, does not; that one loses its unfolding
    // first. Naming was tried before that only, and `Pack` was then dropped
    // (`SSet.Subcomplex.unionProd.ι₁`).
    final keeps = decl(
      'Foo.keeps',
      'theorem',
      inverseTelescope(
        pi,
        pi(
          'h',
          app(c('Function.LeftInverse', ['u_1', 'u_2']), [
            bvar(3),
            bvar(2),
            bvar(1),
            bvar(0),
          ]),
          app(c('Foo.Pack', ['u_1', 'u_2']), [
            bvar(4),
            bvar(3),
            bvar(2),
            bvar(1),
            bvar(0),
          ]),
        ),
      ),
    );
    ImportOutcome rejecting(ImportedModule m) {
      final o = importAndCheck(m);
      final unfolds = externOf(m, 'Function.LeftInverse').value != null;
      final hasPack = m.externs.any((e) => e.leanName == 'Foo.Pack');
      final named = m.statedImplicits.containsKey('FooPack');
      return ImportOutcome(
        o.source,
        o.imported,
        [
          ...o.mismatches,
          if (unfolds) 'FunctionLeftInverse',
          if (hasPack && (unfolds || !named)) 'FooPack',
        ],
        o.diagnostics,
        o.compilation,
      );
    }

    final outcome = checkDroppingMismatches(
      convert([keeps], [leftInverse, pack]),
      rejecting,
      bulk: true,
    );
    expect(outcome.mismatches, isEmpty);
    expect(outcome.imported.statedImplicits, contains('FooPack'));
    expect(externOf(outcome.imported, 'Function.LeftInverse').value, isNull);
    expect(outcome.imported.theorems.map((t) => t.ref.name), ['keeps']);
  });

  test('a mentioned definition becomes a transparent extern', () {
    final m = convert([packed, trivial], [leftInverse, rightInverse, pack]);
    expect(m.problems, isEmpty);
    expect(
      externOf(m, 'Function.RightInverse').value,
      isNotNull,
      reason: 'its body converts',
    );
    expect(externOf(m, 'Function.LeftInverse').value, isA<IrQuant>());
    // A constant with no value (an axiom here) stays opaque.
    expect(externOf(m, 'Foo.Pack').value, isNull);
    final printed = const ImportPrinter().print(m);
    expect(
      printed,
      contains(
        '= Function.RightInverse from Foo unfolds to '
        'FunctionLeftInverse(f, g)',
      ),
    );
  });

  test('an unfolding is converted under the extern\'s own parameter names '
      '(0.108.0)', () {
    // `LeftInverse` as before, but its value's λs named `p`, `q` (not the
    // type's `g`, `f`, the extern's parameters), and its `∀` binder `g`.
    // Converted under the Lean λs' names, that `g` stayed `g`, and printed
    // under the extern's parameter `g` it shadowed it (PL2014).
    final renamed = decl(
      'Function.LeftInverse',
      'definition',
      inverseTelescope(pi, prop),
      value: lam(
        'α',
        sort('u_1'),
        lam(
          'β',
          sort('u_2'),
          lam(
            'p',
            pi('a', bvar(0), bvar(2)),
            lam(
              'q',
              pi('a', bvar(2), bvar(2)),
              pi(
                'g',
                bvar(3),
                app(c('Eq', ['u_1']), [
                  bvar(4),
                  app(bvar(2), [
                    app(bvar(1), [bvar(0)]),
                  ]),
                  bvar(0),
                ]),
              ),
            ),
          ),
          'implicit',
        ),
        'implicit',
      ),
    );
    final m = convert([packed, trivial], [renamed, rightInverse, pack]);
    expect(m.problems, isEmpty);
    final outcome = checkDroppingMismatches(m, importAndCheck, bulk: true);
    expect(outcome.mismatches, isEmpty);
    expect(
      outcome.diagnostics.where((d) => d.code.id == 'PL2014'),
      isEmpty,
      reason: outcome.source,
    );
    expect(outcome.source, contains("g'"));
  });

  test('an instance Π of data reads back as one (0.109.0)', () {
    // `∀ (h : [inst : LE ℕ] → ℕ), True`: before, the Π read as explicit and
    // printed as `(inst: LE(ℕ)) → ℕ`, which Lean's term is not.
    final m = convert([
      decl(
        'Foo.inst_pi',
        'theorem',
        pi(
          'h',
          pi('inst', app(c('LE', ['0']), [c('Nat')]), c('Nat'), 'instImplicit'),
          c('True'),
        ),
        levels: const [],
      ),
    ], const []);
    expect(m.problems, isEmpty);
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty);
    expect(outcome.source, contains('[inst: LE(ℕ)] → ℕ'));
  });

  test('only the module\'s own instances, by their conclusion, make its '
      'definitions Lean constants (0.112.0)', () {
    final type0 = {
      'k': 'sort',
      'l': {
        'k': 'succ',
        'l': {'k': 'zero'},
      },
    };
    // def D : Type := ℕ, one of the module's own declarations, so the
    // import redefines it (the generated Lean writes `Imported.D`, where
    // Lean's instances are at `Foo.D`).
    final d = decl(
      'Foo.D',
      'definition',
      type0,
      value: c('Nat'),
      levels: const [],
    );
    // class C (α : Type); op {α} [C α] : α; and an instance-reducible
    // `instC` of type `C [instanceCarrier]` (or [instanceType]), declared
    // in [instanceModule].
    List<Object> constants(
      Object instanceCarrier, {
      String instanceModule = 'Foo',
      Object? instanceType,
    }) => [
      decl('Nat', 'inductive', type0, levels: const []),
      decl('Foo.C', 'inductive', pi('α', type0, type0), levels: const []),
      {
        ...decl(
          'Foo.instC',
          'definition',
          instanceType ?? app(c('Foo.C'), [instanceCarrier]),
          levels: const [],
        ),
        'instanceReducible': true,
        'module': instanceModule,
      },
      decl(
        'Foo.op',
        'axiom',
        pi(
          'α',
          type0,
          pi('inst', app(c('Foo.C'), [bvar(0)]), bvar(1), 'instImplicit'),
          'implicit',
        ),
        levels: const [],
      ),
    ];
    // theorem t : @op T instC = @op T instC, at [carrier].
    Map<String, Object?> theorem(Object carrier) {
      final op = app(c('Foo.op'), [carrier, c('Foo.instC')]);
      return decl(
        'Foo.t',
        'theorem',
        app(
          {
            'k': 'const',
            'n': 'Eq',
            'ls': [
              {
                'k': 'succ',
                'l': {'k': 'zero'},
              },
            ],
          },
          [carrier, op, op],
        ),
        levels: const [],
      );
    }

    /// Whether `D` is imported as a ProofLang definition (a copy) in [m],
    /// which must import cleanly.
    bool copied(ImportedModule m) {
      expect(m.problems, isEmpty);
      return m.definitions.any((x) => x.ref.name == 'D');
    }

    // Keyed at `D` by this module's own instance: `D` is no copy but the
    // Lean constant (an extern), at which Lean's search finds the
    // instance, so it is left to search, not stated.
    final own = convert([d, theorem(c('Foo.D'))], constants(c('Foo.D')));
    expect(copied(own), isFalse);
    expect(const ImportPrinter().print(own), isNot(contains('instC')));
    // By another module's instance: not this rule's (the roadmap's
    // remaining case); `D` stays a checked definition.
    expect(
      copied(
        convert([
          d,
          theorem(c('Foo.D')),
        ], constants(c('Foo.D'), instanceModule: 'Bar')),
      ),
      isTrue,
    );
    // Instance-reducible but no instance (`D → ℕ`, no class concluded, as
    // `Nat.add`): `D` stays a definition.
    expect(
      copied(
        convert([
          d,
          theorem(c('Nat')),
        ], constants(c('Nat'), instanceType: pi('x', c('Foo.D'), c('Nat')))),
      ),
      isTrue,
    );
    // By an instance hypothesis (0.129.0, `SuccOrder (WithTop α)`'s `[∀ a,
    // Decidable (succ a = a)]`): `[C D] → C ℕ`, whose `C D` search must
    // find in turn, at the Lean constant.
    Object needing(String binderInfo) => pi(
      'i',
      app(c('Foo.C'), [c('Foo.D')]),
      app(c('Foo.C'), [c('Nat')]),
      binderInfo,
    );
    expect(
      copied(
        convert([
          d,
          theorem(c('Nat')),
        ], constants(c('Nat'), instanceType: needing('instImplicit'))),
      ),
      isFalse,
    );
    // Not by an explicit one, which search does not fill.
    expect(
      copied(
        convert([
          d,
          theorem(c('Nat')),
        ], constants(c('Nat'), instanceType: needing('default'))),
      ),
      isTrue,
    );
  });

  test('a definition the module\'s own instances are keyed on is the Lean '
      'constant (0.112.0)', () {
    final type0 = {
      'k': 'sort',
      'l': {
        'k': 'succ',
        'l': {'k': 'zero'},
      },
    };
    final subtype = {
      'k': 'const',
      'n': 'Subtype',
      'ls': [
        {
          'k': 'succ',
          'l': {'k': 'zero'},
        },
      ],
    };
    // def P (n : ℕ) : Prop := True: one of the module's own.
    final p = decl(
      'Foo.P',
      'definition',
      pi('n', c('Nat'), prop),
      value: lam('n', c('Nat'), c('True')),
      levels: const [],
    );
    // abbrev S : Type := {n : ℕ // P n}, a constant the theorem mentions.
    final s = decl(
      'Foo.S',
      'definition',
      type0,
      value: app(subtype, [c('Nat'), c('Foo.P')]),
      levels: const [],
      reducible: true,
    );
    // instance instC : C S, the module's own, keyed on `S`, so on `P`.
    // `C` is a class by an instance binder over it (`useC {α} [C α]`), as
    // the importer reads classes from the export.
    final cClass = decl('Foo.C', 'inductive', pi('α', type0, type0));
    final useC = decl(
      'Foo.useC',
      'axiom',
      pi(
        'α',
        type0,
        pi('inst', app(c('Foo.C'), [bvar(0)]), prop, 'instImplicit'),
        'implicit',
      ),
    );
    final instC = {
      ...decl(
        'Foo.instC',
        'definition',
        app(c('Foo.C'), [c('Foo.S')]),
        levels: const [],
      ),
      'instanceReducible': true,
    };
    // theorem t : ∀ (x : S) (y : {n : ℕ // P n}), True: it mentions
    // `Subtype` too, as an unfolding mentions only what the import has.
    final t = decl(
      'Foo.t',
      'theorem',
      pi(
        'x',
        c('Foo.S'),
        pi('y', app(subtype, [c('Nat'), c('Foo.P')]), c('True')),
      ),
    );
    final nat = decl('Nat', 'inductive', type0, levels: const []);
    final subtypeConstant = decl(
      'Subtype',
      'inductive',
      pi('α', sort('u'), pi('p', pi('a', bvar(0), prop), sort('u'))),
      levels: const ['u'],
    );

    // With the instance: `P` is the Lean constant, an extern with its
    // unfolding, and `S` unfolds to the subtype of that extern.
    final m = convert([p, t], [nat, s, subtypeConstant, cClass, useC, instC]);
    expect(m.problems, isEmpty);
    expect(m.definitions.map((d) => d.ref.name), isNot(contains('P')));
    final pExtern = externOf(m, 'Foo.P');
    expect(pExtern.value, isNotNull);
    final unfolding = externOf(m, 'Foo.S').value;
    expect(unfolding, isNotNull);
    expect(referencedConstants(unfolding!), contains(pExtern.ref));
    expect(importAndCheck(m).mismatches, isEmpty);
    // Without it: `P` is a ProofLang definition, as before.
    final plain = convert([p, t], [nat, s, subtypeConstant]);
    expect(plain.definitions.map((d) => d.ref.name), contains('P'));
  });

  test('a definition given as an instance is the Lean constant (0.133.0)', () {
    // `Filter.lawfulMonad : @LawfulMonad Filter Filter.monad`: Lean does not
    // unfold a copy of `Filter.monad`, a plain `def`, where it compares
    // instances.
    final type0 = {
      'k': 'sort',
      'l': {
        'k': 'succ',
        'l': {'k': 'zero'},
      },
    };
    final cClass = decl(
      'Foo.C',
      'inductive',
      pi('α', type0, type0),
      levels: const [],
    );
    final anyC = decl(
      'Foo.anyC',
      'axiom',
      app(c('Foo.C'), [c('Nat')]),
      levels: const [],
    );
    // Foo.Law : (α : Type) → [C α] → Prop, and Foo.Of, `C α` a value.
    Map<String, Object?> law(String name, String info) => decl(
      name,
      'axiom',
      pi('α', type0, pi('inst', app(c('Foo.C'), [bvar(0)]), prop, info)),
      levels: const [],
    );
    // def own : C Nat := anyC, one of the module's own.
    Map<String, Object?> own({
      required bool reducible,
      required bool registered,
    }) => {
      ...decl(
        'Foo.own',
        'definition',
        app(c('Foo.C'), [c('Nat')]),
        value: c('Foo.anyC'),
        levels: const [],
      ),
      if (reducible) 'instanceReducible': true,
      if (!registered) 'unregisteredInstance': true,
    };
    // theorem t : law Nat own
    ImportedModule imported(
      String law_, {
      bool reducible = true,
      bool registered = false,
    }) => convert(
      [
        own(reducible: reducible, registered: registered),
        decl('Foo.t', 'theorem', app(c(law_), [c('Nat'), c('Foo.own')])),
      ],
      [
        decl('Nat', 'inductive', type0, levels: const []),
        cClass,
        anyC,
        law('Foo.Law', 'instImplicit'),
        law('Foo.Of', 'default'),
      ],
    );

    final m = imported('Foo.Law');
    expect(m.problems, isEmpty);
    expect(m.definitions, isEmpty);
    expect(externOf(m, 'Foo.own').leanName, 'Foo.own');
    expect(importAndCheck(m).mismatches, isEmpty);
    // Given as a value, never unfolded as an instance, or left to Lean's
    // search, which finds the original: a checked definition.
    for (final other in [
      imported('Foo.Of'),
      imported('Foo.Law', reducible: false),
      imported('Foo.Law', registered: true),
    ]) {
      expect(other.definitions.map((d) => d.ref.name), ['own']);
    }
  });

  test('a definition an abbreviated class is at is the Lean constant '
      '(0.148.0)', () {
    // `HomologicalComplex.HasHomology K i := (K.sc i).HasHomology`, `K.sc i`
    // being `(shortComplexFunctor C c i).obj K`: a local instance of it is
    // none at a copy of `shortComplexFunctor`.
    final type0 = {
      'k': 'sort',
      'l': {
        'k': 'succ',
        'l': {'k': 'zero'},
      },
    };
    final natToNat = pi('n', c('Nat'), c('Nat'));
    // class Foo.C (n : ℕ), and def Foo.f (n : ℕ) : ℕ := n
    final cClass = decl(
      'Foo.C',
      'inductive',
      pi('n', c('Nat'), type0),
      levels: const [],
    );
    final f = decl(
      'Foo.f',
      'definition',
      natToNat,
      value: lam('n', c('Nat'), bvar(0)),
      levels: const [],
    );
    // [abbrev] Foo.Has (n : ℕ) := Foo.C (Foo.f n), or as a [family] of them
    // (0.153.0, `GradedObject.HasMap X p := ∀ j, HasCoproduct …`), `∀ j,
    // Foo.C (Foo.f j)`.
    ImportedModule imported({required bool reducible, bool family = false}) {
      final at = app(c('Foo.C'), [
        app(c('Foo.f'), [bvar(0)]),
      ]);
      return convert(
        [
          f,
          decl(
            'Foo.Has',
            'definition',
            pi('n', c('Nat'), type0),
            value: lam('n', c('Nat'), family ? pi('j', c('Nat'), at) : at),
            levels: const [],
            reducible: reducible,
          ),
          decl(
            'Foo.t',
            'theorem',
            pi('n', c('Nat'), pi('h', app(c('Foo.Has'), [bvar(0)]), c('True'))),
          ),
        ],
        [
          decl('Nat', 'inductive', type0, levels: const []),
          cClass,
          // `Foo.C` is a class, as an instance binder is of it.
          decl(
            'Foo.useC',
            'axiom',
            pi(
              'n',
              c('Nat'),
              pi('inst', app(c('Foo.C'), [bvar(0)]), prop, 'instImplicit'),
            ),
            levels: const [],
          ),
        ],
      );
    }

    for (final family in [false, true]) {
      final m = imported(reducible: true, family: family);
      expect(m.definitions.map((d) => d.ref.name), isNot(contains('f')));
      expect(externOf(m, 'Foo.f').value, isNotNull);
      expect(importAndCheck(m).mismatches, isEmpty);
      // Another definition is no class to search.
      expect(
        imported(
          reducible: false,
          family: family,
        ).definitions.map((d) => d.ref.name),
        contains('f'),
      );
    }
  });

  test('the definition using the unfolding reads back', () {
    final m = convert([packed, trivial], [leftInverse, rightInverse, pack]);
    final outcome = checkDroppingMismatches(m, importAndCheck, bulk: true);
    expect(outcome.mismatches, isEmpty);
    expect(outcome.imported.definitions.map((d) => d.ref.name), ['packed']);
    // Without unfoldings, its ProofLang form does not elaborate.
    final opaque = m.withoutUnfoldings({for (final e in m.externs) e.ref.name});
    expect(importAndCheck(opaque).mismatches, contains('packed'));
  });

  test('an unfolding mentions only what the import already has', () {
    // RightInverse unfolding to a constant nothing else mentions.
    final m = convert(
      [packed, trivial],
      [
        leftInverse,
        decl(
          'Function.RightInverse',
          'definition',
          inverseTelescope(pi, prop),
          value: rightInverseValue('Foo.Elsewhere'),
        ),
        decl('Foo.Elsewhere', 'definition', inverseTelescope(pi, prop)),
        pack,
      ],
    );
    expect(externOf(m, 'Function.RightInverse').value, isNull);
    expect(m.externs.map((e) => e.leanName), isNot(contains('Foo.Elsewhere')));
  });

  test('an extern comes after the externs its unfolding mentions', () {
    // `Function.RightInverse` is created first (the declaration's type
    // mentions it); its unfolding mentions `LeftInverse`, created later.
    final m = convert([packed, trivial], [leftInverse, rightInverse, pack]);
    final order = m.externs.map((e) => e.leanName).toList();
    expect(
      order.indexOf('Function.LeftInverse'),
      lessThan(order.indexOf('Function.RightInverse')),
    );
  });

  test('an unfolding that would close a cycle is dropped', () {
    // LeftInverse unfolding to RightInverse and back.
    final cyclicLeft = decl(
      'Function.LeftInverse',
      'definition',
      inverseTelescope(pi, prop),
      value: inverseTelescope(
        lam,
        app(c('Function.RightInverse', ['u_2', 'u_1']), [
          bvar(2),
          bvar(3),
          bvar(0),
          bvar(1),
        ]),
      ),
    );
    final m = convert([packed, trivial], [cyclicLeft, rightInverse, pack]);
    final values = [
      externOf(m, 'Function.LeftInverse').value,
      externOf(m, 'Function.RightInverse').value,
    ];
    expect(values.where((v) => v == null), isNotEmpty);
    // The order is a valid declaration order: the printed source reads.
    expect(importAndCheck(m).diagnostics.where((d) => d.isError), isEmpty);
  });

  test('an unfolding that does not read back is dropped, not the extern', () {
    final m = convert([trivial, packed], [leftInverse, rightInverse, pack]);
    // A wrong unfolding (a natural number where a proposition is due).
    final broken = ImportedModule(
      module: m.module,
      externs: [
        for (final e in m.externs)
          e.leanName == 'Function.RightInverse'
              ? IrExtern(
                  e.ref,
                  params: e.params,
                  type: e.type,
                  leanName: e.leanName,
                  leanModule: e.leanModule,
                  value: IrNatLit(BigInt.one, Prelude.nat.term),
                )
              : e,
      ],
      definitions: m.definitions,
      theorems: m.theorems,
      hashes: m.hashes,
      problems: m.problems,
      origins: m.origins,
    );
    final outcome = checkDroppingMismatches(broken, importAndCheck, bulk: true);
    expect(outcome.mismatches, isEmpty);
    final right = externOf(outcome.imported, 'Function.RightInverse');
    expect(right.value, isNull);
    // What needed the unfolding is dropped, the rest kept.
    expect(outcome.imported.definitions, isEmpty);
    expect(outcome.imported.theorems.map((t) => t.ref.name), ['trivial']);
  });

  test('dropping what an unfolding mentions keeps the extern, opaque', () {
    final m = convert([packed, trivial], [leftInverse, rightInverse, pack]);
    final reduced = m.without({'FunctionLeftInverse'}, 'dropped');
    // RightInverse's type does not mention LeftInverse: it stays, without
    // the unfolding that does.
    final right = externOf(reduced, 'Function.RightInverse');
    expect(right.value, isNull);
    // Pack's type does: dropped, with what uses it.
    expect(reduced.externs.map((e) => e.leanName), isNot(contains('Foo.Pack')));
    expect(reduced.definitions, isEmpty);
    expect(importAndCheck(reduced).mismatches, isEmpty);
  });

  test('an abbrev whose type mentions an imported definition stays one', () {
    // def Foo.T : Type := Nat ; abbrev Foo.Same (x : Foo.T) : Foo.T := x:
    // an abbrev whose type mentions a definition stays a checked
    // definition (unless the self-check rejects it: the next test).
    final type1 = {
      'k': 'sort',
      'l': {
        'k': 'succ',
        'l': {'k': 'zero'},
      },
    };
    final m = convert(
      [
        decl('Foo.T', 'definition', type1, value: c('Nat'), levels: const []),
        decl(
          'Foo.Same',
          'definition',
          pi('x', c('Foo.T'), c('Foo.T')),
          value: lam('x', c('Foo.T'), bvar(0)),
          levels: const [],
          reducible: true,
        ),
        trivial,
      ],
      [decl('Nat', 'inductive', type1, levels: const [])],
    );
    expect(m.definitions.map((d) => d.ref.name), ['T', 'Same']);
    expect(importAndCheck(m).mismatches, isEmpty);
  });

  test('a rejected definition whose type mentions another is an extern, '
      'declared after it (0.84.0)', () {
    // As above, `Foo.Same` rejected by the self-check (as
    // `Relation.SymmGen.decidableRel : DecidableRel (SymmGen r)` was):
    // an extern now, printed after the definition `T` its type mentions.
    final type1 = {
      'k': 'sort',
      'l': {
        'k': 'succ',
        'l': {'k': 'zero'},
      },
    };
    final m = LeanToIr(
      exportOf(
        [
          decl('Foo.T', 'definition', type1, value: c('Nat'), levels: const []),
          decl(
            'Foo.Same',
            'definition',
            pi('x', c('Foo.T'), c('Foo.T')),
            value: lam('x', c('Foo.T'), bvar(0)),
            levels: const [],
          ),
          trivial,
        ],
        [decl('Nat', 'inductive', type1, levels: const [])],
      ),
      module: 'Imported',
      opaqueDefinitions: const {'Foo.Same'},
    ).convert();
    expect(m.definitions.map((d) => d.ref.name), ['T']);
    expect(m.externs.map((e) => e.leanName), contains('Foo.Same'));
    expect(
      ImportPrinter.declarationOrder(m).map((d) => d.ref.name),
      containsAllInOrder(['T', 'FooSame']),
    );
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(outcome.diagnostics.where((d) => d.isError), isEmpty);
  });

  test('a mismatch from a definition its type mentions is decided in the '
      'next round (0.84.0)', () {
    final type1 = {
      'k': 'sort',
      'l': {
        'k': 'succ',
        'l': {'k': 'zero'},
      },
    };
    final export = exportOf(
      [
        decl('Foo.T', 'definition', type1, value: c('Nat'), levels: const []),
        decl(
          'Foo.Same',
          'definition',
          pi('x', c('Foo.T'), c('Foo.T')),
          // At `Nat`, `T` unfolded: only the type mentions `T`.
          value: lam('x', c('Nat'), bvar(0)),
          levels: const [],
        ),
        trivial,
      ],
      [decl('Nat', 'inductive', type1, levels: const [])],
    );
    // `T` rejected; `Same` only while `T` is a definition (its type's
    // meaning moves with `T`'s): once `T` is an extern, `Same` checks.
    ImportOutcome rejecting(ImportedModule m) {
      final o = importAndCheck(m);
      final names = {for (final d in m.definitions) d.ref.name};
      return ImportOutcome(
        o.source,
        o.imported,
        [
          ...o.mismatches,
          if (names.contains('T')) ...['T', 'Same'],
        ],
        o.diagnostics,
        o.compilation,
      );
    }

    final kept = checkDroppingMismatches(
      LeanToIr(export, module: 'Imported').convert(),
      rejecting,
      bulk: true,
      reconvert: (opaque) => LeanToIr(
        export,
        module: 'Imported',
        opaqueDefinitions: opaque,
      ).convert(),
    );
    expect(kept.mismatches, isEmpty);
    expect(kept.imported.definitions.map((d) => d.ref.name), ['Same']);
    expect(kept.imported.externs.map((e) => e.leanName), contains('Foo.T'));
  });

  test('an irreducible definition gets no unfolding', () {
    // Lean does not unfold it, so `rfl` would fail in the generated Lean.
    final m = convert(
      [packed, trivial],
      [
        leftInverse,
        {...rightInverse, 'irreducible': true},
        pack,
      ],
    );
    expect(externOf(m, 'Function.RightInverse').value, isNull);
    expect(externOf(m, 'Function.LeftInverse').value, isNotNull);
  });

  test("the module's own irreducible definition is the Lean constant "
      '(0.149.0)', () {
    // Lean does not unfold `Algebra.TensorProduct.mul`: a theorem about a
    // copy of it is not one about the constant.
    final constants = [leftInverse, rightInverse, pack];
    final m = convert([
      {...packed, 'irreducible': true},
      trivial,
    ], constants);
    expect(m.definitions, isEmpty);
    expect(externOf(m, 'Foo.packed').value, isNull);
    // Any other stays a definition.
    expect(convert([packed, trivial], constants).definitions, hasLength(1));
  });

  test('a reducible definition stays the Lean constant', () {
    // abbrev Foo.Same (α : Sort u_1) : Sort u_1 := α
    final same = decl(
      'Foo.Same',
      'definition',
      pi('α', sort('u_1'), sort('u_1')),
      value: lam('α', sort('u_1'), bvar(0)),
      levels: const ['u_1'],
      reducible: true,
    );
    final m = convert([same, trivial], const []);
    expect(m.definitions, isEmpty);
    final e = externOf(m, 'Foo.Same');
    expect(e.value, isA<IrBVar>());
    expect(
      const ImportPrinter().print(m),
      contains('= Foo.Same from Foo unfolds to α'),
    );
  });

  test('an argument at a type synonym is ascribed with it (0.81.0)', () {
    // abbrev Foo.Same (α : Sort u_1) : Sort u_1 := α; axiom Foo.pick
    // {α : Sort u_1} (a : α) : α; theorem ∀ n : Nat, @Foo.pick (Foo.Same
    // Nat) n = n. Re-elaborated, `FooPick(n)` would solve `α` from `n`'s
    // type, `ℕ`; ascribed, `(n: FooSame(ℕ))`, it is Lean's `Foo.Same Nat`
    // (`Equiv.permCongr_refl`'s `EquivPerm(α')`).
    final same = decl(
      'Foo.Same',
      'definition',
      pi('α', sort('u_1'), sort('u_1')),
      value: lam('α', sort('u_1'), bvar(0)),
      levels: const ['u_1'],
      reducible: true,
    );
    final pick = decl(
      'Foo.pick',
      'axiom',
      pi('α', sort('u_1'), pi('a', bvar(0), bvar(1)), 'implicit'),
      levels: const ['u_1'],
    );
    final one = {
      'k': 'succ',
      'l': {'k': 'zero'},
    };
    final sameNat = app(c('Foo.Same'), [c('Nat')]);
    final t = decl(
      'Foo.t',
      'theorem',
      pi(
        'n',
        c('Nat'),
        app(
          {
            'k': 'const',
            'n': 'Eq',
            'ls': [one],
          },
          [
            sameNat,
            app(c('Foo.pick'), [sameNat, bvar(0)]),
            bvar(0),
          ],
        ),
      ),
      levels: const [],
    );
    final m = convert([t], [same, pick]);
    expect(m.problems, isEmpty);
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(outcome.source, contains('FooPick((n: FooSame(ℕ)))'));
  });

  test('an argument of a synonym type, at its unfolding, is ascribed with '
      'that (0.98.0)', () {
    // The reverse: theorem ∀ n : Foo.Same Nat, @Foo.pick Nat n = n. Read
    // bare, `FooPick(n)` would solve `α` from `n`'s type, `FooSame(ℕ)`;
    // ascribed, `(n: ℕ)`, it is Lean's `Nat` (`OrderIso.ofSurjective_apply`'s
    // `f: OrderEmbedding(α, β)` where the coercion has `RelEmbedding(…)`).
    final same = decl(
      'Foo.Same',
      'definition',
      pi('α', sort('u_1'), sort('u_1')),
      value: lam('α', sort('u_1'), bvar(0)),
      levels: const ['u_1'],
      reducible: true,
    );
    final pick = decl(
      'Foo.pick',
      'axiom',
      pi('α', sort('u_1'), pi('a', bvar(0), bvar(1)), 'implicit'),
      levels: const ['u_1'],
    );
    final one = {
      'k': 'succ',
      'l': {'k': 'zero'},
    };
    final t = decl(
      'Foo.t',
      'theorem',
      pi(
        'n',
        app(c('Foo.Same'), [c('Nat')]),
        app(
          {
            'k': 'const',
            'n': 'Eq',
            'ls': [one],
          },
          [
            c('Nat'),
            app(c('Foo.pick'), [c('Nat'), bvar(0)]),
            bvar(0),
          ],
        ),
      ),
      levels: const [],
    );
    final m = convert([t], [same, pick]);
    expect(m.problems, isEmpty);
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(outcome.source, contains('FooPick((n: ℕ))'));
  });

  test('an argument of a synonym type, at a parameter mentioning '
      'implicits, is ascribed with the parameter (0.101.0)', () {
    // inductive Foo.Rel {α : Type} (r : α → α → Prop) : Type;
    // abbrev Foo.Syn (α : Type) := @Foo.Rel α (fun x y => x = y);
    // axiom Foo.mk (α : Type) : Foo.Syn α;
    // axiom Foo.flip {α : Type} {r : α → α → Prop} (f : Foo.Rel r) :
    //   Foo.Rel r;
    // theorem ∀ α, Foo.flip (Foo.mk α) = Foo.flip (Foo.mk α). Read bare,
    // `FooFlip(FooMk(α))` solves `r` from the synonym's unfolding; Lean's
    // term states it (`RelIso.symm (OrderIso.ofUnique α β)`, whose `r` is
    // `le{PreorderToLE{p}}` where `OrderIso`'s unfolding has `x ≤ y`).
    final one = {
      'k': 'succ',
      'l': {'k': 'zero'},
    };
    final type = {'k': 'sort', 'l': one};
    Map<String, Object?> eq(Object t, Object a, Object b) => app(
      {
        'k': 'const',
        'n': 'Eq',
        'ls': [one],
      },
      [t, a, b],
    );
    // `fun x y => x = y` at `α` (bound [alpha] levels out).
    Map<String, Object?> equality(int alpha) => lam(
      'x',
      bvar(alpha),
      lam('y', bvar(alpha + 1), eq(bvar(alpha + 2), bvar(1), bvar(0))),
    );
    final relation = pi('x', bvar(0), pi('y', bvar(1), prop));
    final rel = decl(
      'Foo.Rel',
      'inductive',
      pi('α', type, pi('r', relation, type), 'implicit'),
      levels: const [],
    );
    final syn = decl(
      'Foo.Syn',
      'definition',
      pi('α', type, type),
      value: lam('α', type, app(c('Foo.Rel'), [bvar(0), equality(0)])),
      levels: const [],
      reducible: true,
    );
    final mk = decl(
      'Foo.mk',
      'axiom',
      pi('α', type, app(c('Foo.Syn'), [bvar(0)])),
      levels: const [],
    );
    final flip = decl(
      'Foo.flip',
      'axiom',
      pi(
        'α',
        type,
        pi(
          'r',
          relation,
          pi(
            'f',
            app(c('Foo.Rel'), [bvar(1), bvar(0)]),
            app(c('Foo.Rel'), [bvar(2), bvar(1)]),
          ),
          'implicit',
        ),
        'implicit',
      ),
      levels: const [],
    );
    final flipped = app(c('Foo.flip'), [
      bvar(0),
      equality(0),
      app(c('Foo.mk'), [bvar(0)]),
    ]);
    final t = decl(
      'Foo.t',
      'theorem',
      pi(
        'α',
        type,
        eq(app(c('Foo.Rel'), [bvar(0), equality(0)]), flipped, flipped),
      ),
      levels: const [],
    );
    final m = convert([t], [rel, syn, mk, flip]);
    expect(m.problems, isEmpty);
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(
      outcome.source,
      contains('FooFlip((FooMk(α): FooRel((λ x: α ↦ λ y: α ↦ x = y))))'),
    );
  });

  group('0.103.0', () {
    // abbrev Foo.Same (α : Sort u_1) := α, as `OrderDual`.
    final same = decl(
      'Foo.Same',
      'definition',
      pi('α', sort('u_1'), sort('u_1')),
      value: lam('α', sort('u_1'), bvar(0)),
      levels: const ['u_1'],
      reducible: true,
    );
    final one = {
      'k': 'succ',
      'l': {'k': 'zero'},
    };
    final type = {'k': 'sort', 'l': one};
    Map<String, Object?> sameOf(Object a) => app(c('Foo.Same'), [a]);

    test('an argument of a synonym type at an implicit that is a variable '
        'is ascribed with it', () {
      // axiom Foo.pick {α : Sort u_1} (a : α) : α;
      // theorem ∀ (α : Type) (n : Foo.Same α), @Foo.pick α n = n. Read
      // bare, `FooPick(n)` solves `α` from `n`'s type, `FooSame(α)`
      // (`⇑(InfHom.dual.symm f) a` of `a: OrderDual(α)`, whose domain Lean's
      // term has as `α`).
      final pick = decl(
        'Foo.pick',
        'axiom',
        pi('α', sort('u_1'), pi('a', bvar(0), bvar(1)), 'implicit'),
        levels: const ['u_1'],
      );
      final t = decl(
        'Foo.t',
        'theorem',
        pi(
          'α',
          type,
          pi(
            'n',
            sameOf(bvar(0)),
            app(
              {
                'k': 'const',
                'n': 'Eq',
                'ls': [one],
              },
              [
                bvar(1),
                app(c('Foo.pick'), [bvar(1), bvar(0)]),
                bvar(0),
              ],
            ),
          ),
        ),
        levels: const [],
      );
      final m = convert([t], [same, pick]);
      expect(m.problems, isEmpty);
      final outcome = importAndCheck(m);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('FooPick((n: α))'));
    });

    // axiom Foo.use {α : Type} (g : α → α) : Prop; and a function [get]
    // into the [synonym]'s type or the plain one. theorem ∀ β, P → P,
    // where P is `@Foo.use A (get β)` at Lean's `A` ([implicit]).
    ImportOutcome functionPassed({
      required Object Function(Object b) declared,
      required Object Function(Object b) implicit,
    }) {
      final use = decl(
        'Foo.use',
        'axiom',
        pi('α', type, pi('g', pi('x', bvar(0), bvar(1)), prop), 'implicit'),
        levels: const [],
      );
      final get = decl(
        'Foo.get',
        'axiom',
        pi('β', type, pi('x', declared(bvar(0)), declared(bvar(1)))),
        levels: const [],
      );
      // P with `β` [beta] levels out.
      Map<String, Object?> used(int beta) => app(c('Foo.use'), [
        implicit(bvar(beta)),
        app(c('Foo.get'), [bvar(beta)]),
      ]);
      final t = decl(
        'Foo.t',
        'theorem',
        pi('β', type, pi('h', used(0), used(1))),
        levels: const [],
      );
      final m = convert([t], [same, use, get]);
      expect(m.problems, isEmpty);
      return importAndCheck(m);
    }

    test('a function into a synonym, at a parameter without it, is '
        'ascribed with the parameter', () {
      // `⇑f : OrderDual(α) → OrderDual(β)` for `InfHom.mk`'s `toFun : α →
      // β`: read bare, `use`'s `α` would be `FooSame(β)`.
      final outcome = functionPassed(declared: sameOf, implicit: (b) => b);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('FooUse((FooGet(β): '));
    });

    test('…and the reverse', () {
      // `⇑f : α → β` for `SupHom.mk`'s `toFun` at `αᵒᵈ`, `βᵒᵈ`.
      final outcome = functionPassed(declared: (b) => b, implicit: sameOf);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('FooUse((FooGet(β): '));
      expect(outcome.source, contains('FooSame(β)'));
    });
  });

  group('0.104.0', () {
    final one = {
      'k': 'succ',
      'l': {'k': 'zero'},
    };
    final type = {'k': 'sort', 'l': one};
    Map<String, Object?> eq(Object t, Object a, Object b) => app(
      {
        'k': 'const',
        'n': 'Eq',
        'ls': [one],
      },
      [t, a, b],
    );
    Map<String, Object?> classOf(Object a) => app(c('Foo.C'), [a]);
    // class Foo.C (α : Type) : Type (an axiom here; an instance binder of
    // `Foo.Hom` makes it known as a class).
    final classC = decl(
      'Foo.C',
      'axiom',
      pi('α', type, type),
      levels: const [],
    );

    group('a class-typed implicit nothing explicit fixes', () {
      // As `InfHomClass.map_inf {F α β} {a : Min α} …`: a class's field
      // takes the class's instance parameters as implicits.
      Map<String, Object?> minOf(Object a) => app(c('Min', ['0']), [a]);
      Map<String, Object?> classDOf(Object a) => app(c('Foo.D'), [a]);
      // class Foo.D (α : Type); axiom Foo.D.toMin {α} (self : D α) : Min α,
      // a parent projection; axiom Foo.useD {α} [D α] (x : α) : Prop and
      // axiom Foo.useMin {α} [Min α] (x : α) : Prop, whose instance
      // binders make both known as classes; axiom Foo.P {p : Prop} (h : p)
      // : Prop, which a statement mentions a proof through.
      final classD = decl(
        'Foo.D',
        'axiom',
        pi('α', type, type),
        levels: const [],
      );
      final toMin = decl(
        'Foo.D.toMin',
        'axiom',
        pi(
          'α',
          type,
          pi('self', classDOf(bvar(0)), minOf(bvar(1))),
          'implicit',
        ),
        levels: const [],
      );
      Map<String, Object?> user(String name, Object Function(Object) cls) =>
          decl(
            name,
            'axiom',
            pi(
              'α',
              type,
              pi('inst', cls(bvar(0)), pi('x', bvar(1), prop), 'instImplicit'),
              'implicit',
            ),
            levels: const [],
          );
      final useD = user('Foo.useD', classDOf);
      final useMin = user('Foo.useMin', minOf);
      // Lean's `class Min (α : Type u)` and `Min.min`, which the prelude
      // stands for.
      final typeU = {
        'k': 'sort',
        'l': {
          'k': 'succ',
          'l': {'k': 'param', 'n': 'u'},
        },
      };
      final minClass = decl(
        'Min',
        'inductive',
        pi('α', typeU, typeU),
        levels: const ['u'],
      );
      final minMin = decl(
        'Min.min',
        'definition',
        pi(
          'α',
          typeU,
          pi(
            'self',
            app(c('Min', ['u']), [bvar(0)]),
            pi('a', bvar(1), pi('b', bvar(2), bvar(3))),
            'instImplicit',
          ),
          'implicit',
        ),
        levels: const ['u'],
      );
      final p = decl(
        'Foo.P',
        'axiom',
        pi('p', prop, pi('h', bvar(0), prop), 'implicit'),
        levels: const [],
      );

      /// Imports `∀ α [inst : I α] (x : α), use x → P (@Foo.get α c x)`:
      /// `I` is `Min` where [local] (`c` is `inst`), else `D` (`c` is
      /// `D.toMin inst`); `axiom Foo.get {α} {c : Min α} (x : α) : R`,
      /// where `R` is `min x x = x` when [mentioned] (Lean's own type
      /// mentions `c`, which the IR's `min` leaves to search), else `x =
      /// x`. Returns the theorem's imported statement, printed, and the
      /// outcome of reading it back.
      (String, ImportOutcome) imported({
        required bool mentioned,
        bool local = false,
      }) {
        // `R` with `α`, `c`, `x` at the given indices.
        Map<String, Object?> result(int alpha, Object cValue, int x) =>
            mentioned
            ? eq(
                bvar(alpha),
                app(c('Min.min', ['0']), [
                  bvar(alpha),
                  cValue,
                  bvar(x),
                  bvar(x),
                ]),
                bvar(x),
              )
            : eq(bvar(alpha), bvar(x), bvar(x));
        final get = decl(
          'Foo.get',
          'axiom',
          pi(
            'α',
            type,
            pi(
              'c',
              minOf(bvar(0)),
              pi('x', bvar(1), result(2, bvar(1), 0)),
              'implicit',
            ),
            'implicit',
          ),
          levels: const [],
        );
        // Under α, inst, x, h (indices 3, 2, 1, 0).
        final cValue = local
            ? bvar(2)
            : app(c('Foo.D.toMin'), [bvar(3), bvar(2)]);
        final t = decl(
          'Foo.t',
          'theorem',
          pi(
            'α',
            type,
            pi(
              'inst',
              local ? minOf(bvar(0)) : classDOf(bvar(0)),
              pi(
                'x',
                bvar(1),
                pi(
                  'h',
                  app(c(local ? 'Foo.useMin' : 'Foo.useD'), [
                    bvar(2),
                    bvar(1),
                    bvar(0),
                  ]),
                  app(c('Foo.P'), [
                    result(3, cValue, 1),
                    app(c('Foo.get'), [bvar(3), cValue, bvar(1)]),
                  ]),
                ),
              ),
              'instImplicit',
            ),
          ),
          levels: const [],
        );
        final m = convert(
          [t],
          [minClass, minMin, classD, toMin, useD, useMin, p, get],
        );
        expect(m.problems, isEmpty);
        return (
          const IrPrinter().term(m.theorems.single.statement),
          importAndCheck(m),
        );
      }

      test('is left to Lean where Lean recovers it', () {
        // Lean's term states `c` (`SemilatticeInf.toMin α _`); the reprint,
        // with no local of type `Min(α)`, leaves it to Lean, as the import
        // now does.
        final (statement, outcome) = imported(mentioned: true);
        expect(statement, contains('FooGet(α, _, x)'));
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
      });

      test('stays stated where Lean could not recover it', () {
        // Lean solves an implicit `_` by unification only: nothing in its
        // type of `Foo.get` gives `c`.
        final (statement, _) = imported(mentioned: false);
        expect(statement, isNot(contains('FooGet(α, _, x)')));
      });

      test('is left to Lean where it is a local too', () {
        // The elaborator does not fill it from the local `inst: Min(α)`;
        // Lean's search finds that local.
        final (statement, outcome) = imported(mentioned: true, local: true);
        expect(statement, contains('FooGet(α, _, x)'));
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
      });
    });

    test("a call's implicits are named where no type can be ascribed", () {
      // axiom Foo.Hom (α β : Type) [C α] : Type;
      // axiom Foo.pe {ι : Type} {π : ι → Type} [inst : C ι] (i : ι) :
      //   @Foo.Hom ι (π i) inst;
      // theorem ∀ ι (π : ι → Type) [inst : C ι] (i : ι),
      //   @Foo.pe ι π inst i = @Foo.pe ι π inst i.
      // `i` does not fix `π`, and the type `FooHom(ι, π(i))` holds its
      // instance left to Lean, so no ascription can (`Pi.evalLatticeHom`).
      final hom = decl(
        'Foo.Hom',
        'axiom',
        pi(
          'α',
          type,
          pi('β', type, pi('inst', classOf(bvar(1)), type, 'instImplicit')),
        ),
        levels: const [],
      );
      final family = pi('i', bvar(0), type);
      final pe = decl(
        'Foo.pe',
        'axiom',
        pi(
          'ι',
          type,
          pi(
            'π',
            family,
            pi(
              'inst',
              classOf(bvar(1)),
              pi(
                'i',
                bvar(2),
                app(c('Foo.Hom'), [
                  bvar(3),
                  app(bvar(2), [bvar(0)]),
                  bvar(1),
                ]),
              ),
              'instImplicit',
            ),
            'implicit',
          ),
          'implicit',
        ),
        levels: const [],
      );
      // Under ι, π, inst, i.
      final called = app(c('Foo.pe'), [bvar(3), bvar(2), bvar(1), bvar(0)]);
      final t = decl(
        'Foo.t',
        'theorem',
        pi(
          'ι',
          type,
          pi(
            'π',
            family,
            pi(
              'inst',
              classOf(bvar(1)),
              pi(
                'i',
                bvar(2),
                eq(
                  app(c('Foo.Hom'), [
                    bvar(3),
                    app(bvar(2), [bvar(0)]),
                    bvar(1),
                  ]),
                  called,
                  called,
                ),
              ),
              'instImplicit',
            ),
          ),
        ),
        levels: const [],
      );
      final m = convert([t], [classC, hom, pe]);
      expect(m.problems, isEmpty);
      final outcome = importAndCheck(m);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('FooPe{ι := ι, π := π}(i)'));
    });
  });

  test('…on the f(a){i} path too, and not at a proposition', () {
    // abbrev Foo.Same (α : Sort u_1) := α; class Foo.C (α : Sort u_1);
    // axiom Foo.pickI {α : Sort u_1} (a : α) [Foo.C α] : α;
    // abbrev Foo.P (p : Prop) : Prop := p.
    final same = decl(
      'Foo.Same',
      'definition',
      pi('α', sort('u_1'), sort('u_1')),
      value: lam('α', sort('u_1'), bvar(0)),
      levels: const ['u_1'],
      reducible: true,
    );
    final classC = decl(
      'Foo.C',
      'axiom',
      pi('α', sort('u_1'), sort('u_1')),
      levels: const ['u_1'],
    );
    final pickI = decl(
      'Foo.pickI',
      'axiom',
      pi(
        'α',
        sort('u_1'),
        pi(
          'a',
          bvar(0),
          pi('inst', app(c('Foo.C'), [bvar(1)]), bvar(2), 'instImplicit'),
        ),
        'implicit',
      ),
      levels: const ['u_1'],
    );
    final propSyn = decl(
      'Foo.P',
      'definition',
      pi('p', prop, prop),
      value: lam('p', prop, bvar(0)),
      levels: const [],
      reducible: true,
    );
    final use = decl(
      'Foo.use',
      'axiom',
      pi('α', sort('u_1'), pi('a', bvar(0), bvar(1)), 'implicit'),
      levels: const ['u_1'],
    );
    final one = {
      'k': 'succ',
      'l': {'k': 'zero'},
    };
    final sameNat = app(c('Foo.Same'), [c('Nat')]);
    // axiom Foo.inst (m : Nat) : Foo.C (Foo.Same Nat), and
    // ∀ (n : Nat), @Foo.pickI (Foo.Same Nat) n (Foo.inst n) = n: the
    // instance, built from `n`, stated after the call.
    final inst = decl(
      'Foo.inst',
      'axiom',
      pi('m', c('Nat'), app(c('Foo.C'), [sameNat])),
      levels: const [],
    );
    final t = decl(
      'Foo.t',
      'theorem',
      pi(
        'n',
        c('Nat'),
        app(
          {
            'k': 'const',
            'n': 'Eq',
            'ls': [one],
          },
          [
            sameNat,
            app(c('Foo.pickI'), [
              sameNat,
              bvar(0),
              app(c('Foo.inst'), [bvar(0)]),
            ]),
            bvar(0),
          ],
        ),
      ),
      levels: const [],
    );
    // ∀ (q : Prop) (h : Foo.P q), @Foo.use (Foo.P q) h = h: a proof needs
    // no ascription.
    final u = decl(
      'Foo.u',
      'theorem',
      pi(
        'q',
        prop,
        pi(
          'h',
          app(c('Foo.P'), [bvar(0)]),
          app(
            {
              'k': 'const',
              'n': 'Eq',
              'ls': [
                {'k': 'zero'},
              ],
            },
            [
              app(c('Foo.P'), [bvar(1)]),
              app(c('Foo.use'), [
                app(c('Foo.P'), [bvar(1)]),
                bvar(0),
              ]),
              bvar(0),
            ],
          ),
        ),
      ),
      levels: const [],
    );
    final m = convert([t, u], [same, classC, pickI, propSyn, use, inst]);
    expect(m.problems, isEmpty);
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(outcome.source, contains('FooPickI((n: FooSame(ℕ))){FooInst(n)}'));
    expect(outcome.source, contains('FooUse(h)'));
  });

  group('universe levels', () {
    // Foo.U.{r, s} (α : Sort s) : Sort (max s r), as `ULift`;
    // Foo.up.{r, s} {α : Sort s} (a : α) : Foo.U.{r, s} α, as `ULift.up`.
    final u = decl(
      'Foo.U',
      'axiom',
      pi('α', sort('s'), {
        'k': 'sort',
        'l': {
          'k': 'max',
          'a': {'k': 'param', 'n': 's'},
          'b': {'k': 'param', 'n': 'r'},
        },
      }),
      levels: const ['r', 's'],
    );
    final up = decl(
      'Foo.up',
      'axiom',
      pi(
        'α',
        sort('s'),
        pi('a', bvar(0), app(c('Foo.U', ['r', 's']), [bvar(1)])),
        'implicit',
      ),
      levels: const ['r', 's'],
    );
    // theorem Foo.t (α : Sort s) (a : α) (p : Foo.U.{r, s} α → Prop) :
    //   [p (Foo.up a) →] True, as `PUnit.max_eq` uses `PUnit.unit`.
    Map<String, Object?> theorem(String name, {required bool usesUp}) => decl(
      name,
      'theorem',
      pi(
        'α',
        sort('s'),
        pi(
          'a',
          bvar(0),
          pi(
            'p',
            pi('x', app(c('Foo.U', ['r', 's']), [bvar(1)]), prop),
            usesUp
                ? pi(
                    'h',
                    app(bvar(0), [
                      app(c('Foo.up', ['r', 's']), [bvar(2), bvar(1)]),
                    ]),
                    c('True'),
                  )
                : c('True'),
          ),
        ),
      ),
      levels: const ['r', 's'],
    );
    // theorem Foo.up_spec.{r, s} {α : Sort s} (a : α) :
    //   Foo.U.{r, s} α = Foo.U.{r, s} α — its `r` only in a constant's
    // levels, as `ULift.down_up`'s; and a definition whose value cites it
    // (`Equiv.ulift` cites `ULift.down_up`).
    Map<String, Object?> uOf(int i) => app(c('Foo.U', ['r', 's']), [bvar(i)]);
    final upSpec = decl(
      'Foo.up_spec',
      'theorem',
      pi(
        'α',
        sort('s'),
        pi('a', bvar(0), app(c('Eq', ['s']), [sort('s'), uOf(1), uOf(1)])),
        'implicit',
      ),
      levels: const ['r', 's'],
    );
    final citing = decl(
      'Foo.citing',
      'definition',
      pi(
        'α',
        sort('s'),
        pi('a', bvar(0), app(c('Eq', ['s']), [sort('s'), uOf(1), uOf(1)])),
        'implicit',
      ),
      value: lam(
        'α',
        sort('s'),
        lam(
          'a',
          bvar(0),
          app(c('Foo.up_spec', ['r', 's']), [bvar(1), bvar(0)]),
        ),
        'implicit',
      ),
      levels: const ['r', 's'],
    );

    test("a theorem's level only a constant argument mentions is refused", () {
      final m = convert([citing, trivial], [u, upSpec]);
      // The definition's value cites it: not a definition, and not an
      // extern of the theorem.
      expect(m.definitions, isEmpty);
      expect(m.externs.map((e) => e.leanName), isNot(contains('Foo.up_spec')));
      final t = convert([upSpec, trivial], [u]);
      expect(
        '${t.problems}',
        isNot(contains('universe level')),
        reason: 'as a theorem of its own it is fine: its statement is all',
      );
    });

    test("a theorem's level an explicit parameter's type fixes is fine", () {
      // theorem Foo.up_refl.{r, s} {α : Sort s} (u : Foo.U.{r, s} α) :
      //   u = u — `r` only in `Foo.U.{r, s}`'s levels, but of an explicit
      // parameter (as `PUnit.subsingleton (a b : PUnit.{u})`): each use
      // passes an argument of that type.
      final upRefl = decl(
        'Foo.up_refl',
        'theorem',
        pi(
          'α',
          sort('s'),
          pi('u', uOf(0), app(c('Eq', ['s']), [uOf(1), bvar(0), bvar(0)])),
          'implicit',
        ),
        levels: const ['r', 's'],
      );
      // def Foo.cites {α} (u : Foo.U α) : u = u := Foo.up_refl u
      final cites = decl(
        'Foo.cites',
        'definition',
        pi(
          'α',
          sort('s'),
          pi('u', uOf(0), app(c('Eq', ['s']), [uOf(1), bvar(0), bvar(0)])),
          'implicit',
        ),
        value: lam(
          'α',
          sort('s'),
          lam(
            'u',
            uOf(0),
            app(c('Foo.up_refl', ['r', 's']), [bvar(1), bvar(0)]),
          ),
          'implicit',
        ),
        levels: const ['r', 's'],
      );
      final m = convert([cites, trivial], [u, upRefl]);
      expect('${m.problems}', isNot(contains('universe level')));
      expect(m.definitions.map((d) => d.ref.name), ['cites']);
    });

    test("a theorem's level its constants tie to a sort is stated "
        '(0.142.0)', () {
      // theorem Foo.tied.{r, s} {α : Sort s} (β : Sort r) (a : α) :
      //   Foo.U.{r, s} α = Foo.U.{r, s} α — as `ContinuousMap.uliftEquiv.
      // _proof_2`: `ULift(X)` does not say that its universe is `Y`'s, and
      // Lean generalizes it. Refused from 0.134.0 on, until a use of
      // `Foo.U` could state it.
      final tied = decl(
        'Foo.tied',
        'theorem',
        pi(
          'α',
          sort('s'),
          pi(
            'β',
            sort('r'),
            pi('a', bvar(1), app(c('Eq', ['s']), [sort('s'), uOf(2), uOf(2)])),
          ),
          'implicit',
        ),
        levels: const ['r', 's'],
      );
      // def Foo.citesTied {α} (β) (a : α) : U α = U α := Foo.tied β a
      final cites = decl(
        'Foo.citesTied',
        'definition',
        pi(
          'α',
          sort('s'),
          pi(
            'β',
            sort('r'),
            pi('a', bvar(1), app(c('Eq', ['s']), [sort('s'), uOf(2), uOf(2)])),
          ),
          'implicit',
        ),
        value: lam(
          'α',
          sort('s'),
          lam(
            'β',
            sort('r'),
            lam(
              'a',
              bvar(1),
              app(c('Foo.tied', ['r', 's']), [bvar(2), bvar(1), bvar(0)]),
            ),
          ),
          'implicit',
        ),
        levels: const ['r', 's'],
      );
      final m = convert([cites, trivial], [u, tied]);
      expect(m.problems, isEmpty);
      expect(m.definitions.map((d) => d.ref.name), ['citesTied']);
      final levelParams = {
        for (final e in m.externs) e.leanName: e.levelParams,
      };
      expect(levelParams['Foo.U'], ['r', 's']);
      expect(levelParams['Foo.tied'], ['r', 's']);
      // As a theorem of its own it is stated, and Lean checks the proof.
      expect(convert([tied, trivial], [u]).theorems, hasLength(2));
    });

    test("another constant's such level is left to its use", () {
      // `Foo.up a` (as `PUnit.unit`): its use beside `p`'s binder fixes it.
      final m = convert([theorem('Foo.t', usesUp: true)], [u, up]);
      expect(m.problems, isEmpty);
      expect(m.theorems, hasLength(1));
    });

    test('a level a sort of the type mentions is fine', () {
      // `Foo.U`'s `r` is in its type's `Sort (max s r)`, which ProofLang
      // prints (as `LinOrd → Type(u + 1)`), so Lean infers it.
      final m = convert([theorem('Foo.t', usesUp: false)], [u, up]);
      expect(m.problems, isEmpty);
      expect(m.externs.map((e) => e.leanName), ['Foo.U']);
    });
  });

  group('0.105.0: a numeral whose instance its type determines', () {
    final one = {
      'k': 'succ',
      'l': {'k': 'zero'},
    };
    final type = {'k': 'sort', 'l': one};
    final typeU = {
      'k': 'sort',
      'l': {
        'k': 'succ',
        'l': {'k': 'param', 'n': 'u'},
      },
    };
    final zero = {'k': 'nat', 'v': '0'};
    // Lean's `Nat`, `class OfNat (α : Type u) (n : ℕ)` and `OfNat.ofNat`.
    final nat = decl('Nat', 'inductive', type, levels: const []);
    final ofNat = decl(
      'OfNat',
      'inductive',
      pi('α', typeU, pi('n', c('Nat'), typeU)),
      levels: const ['u'],
    );
    final ofNatOfNat = decl(
      'OfNat.ofNat',
      'definition',
      pi(
        'α',
        typeU,
        pi(
          'n',
          c('Nat'),
          pi(
            'self',
            app(c('OfNat', ['u']), [bvar(1), bvar(0)]),
            bvar(2),
            'instImplicit',
          ),
        ),
        'implicit',
      ),
      levels: const ['u'],
    );
    // axiom Foo.T (n : ℕ) : Type, as `Fin`; Foo.zero (n m : ℕ) : OfNat
    // (Foo.T n) 0, an instance of its own (`m` unused by the type),
    // instance-reducible as every instance is unless [instance] is false.
    final t = decl('Foo.T', 'axiom', pi('n', c('Nat'), type), levels: const []);
    Map<String, Object?> tOf(Object n) => app(c('Foo.T'), [n]);
    Map<String, Object?> zeroInstance({required bool instance}) => {
      ...decl(
        'Foo.zero',
        'axiom',
        pi(
          'n',
          c('Nat'),
          pi('m', c('Nat'), app(c('OfNat', ['0']), [tOf(bvar(1)), zero])),
        ),
        levels: const [],
      ),
      if (instance) 'instanceReducible': true,
    };

    /// `∀ n m : ℕ, (0 : T n) = (0 : T n)`, its numerals at `Foo.zero n
    /// [instanceArg]` (`m` at 0, `n` at 1); with [competing], a local
    /// `(z : OfNat (T n) 0)` after `m` (`m` then at 1, `n` at 2).
    ImportedModule imported(
      int instanceArg, {
      bool instance = true,
      bool competing = false,
    }) {
      final shift = competing ? 1 : 0;
      final n = bvar(1 + shift);
      final numeral = app(c('OfNat.ofNat', ['0']), [
        tOf(n),
        zero,
        app(c('Foo.zero'), [n, bvar(instanceArg + shift)]),
      ]);
      final statement = app(
        {
          'k': 'const',
          'n': 'Eq',
          'ls': [one],
        },
        [tOf(n), numeral, numeral],
      );
      final theorem = decl(
        'Foo.t',
        'theorem',
        pi(
          'n',
          c('Nat'),
          pi(
            'm',
            c('Nat'),
            competing
                ? pi(
                    'z',
                    app(c('OfNat', ['0']), [tOf(bvar(1)), zero]),
                    statement,
                  )
                : statement,
          ),
        ),
        levels: const [],
      );
      return convert(
        [theorem],
        [nat, ofNat, ofNatOfNat, t, zeroInstance(instance: instance)],
      );
    }

    test('is read as the numeral at that type', () {
      // `Foo.zero n n`: only `n`, which `T n` mentions (`Fin.instOfNat (n
      // + 1) …` at `Fin (n + 1)`).
      final m = imported(1);
      expect(m.problems, isEmpty);
      final outcome = importAndCheck(m);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('(0: FooT(n))'));
    });

    // Where search may miss it, the instance is stated (since 0.139.0;
    // refused before).
    void expectStated(ImportedModule m, String numeral) {
      expect(m.problems, isEmpty);
      final outcome = importAndCheck(m);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('$numeral = $numeral'));
    }

    test("does not keep its instance's proof out of an unfolding "
        '(0.145.0)', () {
      // `abbrev Foo.Two (n : ℕ) : Type := Foo.At n (@OfNat.ofNat (Foo.T n) 0
      // (Foo.lit n Foo.two._proof_1))`, as `EuclideanSpace 𝕜 n := PiLp 2 …`:
      // the numeral is written `0`. A proof outside a numeral still does.
      ImportedModule given({required bool inNumeral}) {
        Object numeral(Object proof, {int n = 0}) =>
            app(c('OfNat.ofNat', ['0']), [
              tOf(bvar(n)),
              zero,
              app(c('Foo.zero'), [bvar(n), proof]),
            ]);
        final proof = c('Foo.Two._proof_1');
        final two = decl(
          'Foo.Two',
          'definition',
          pi('n', c('Nat'), type),
          value: lam(
            'n',
            c('Nat'),
            app(c('Foo.At'), [
              bvar(0),
              numeral(inNumeral ? proof : bvar(0)),
              if (inNumeral) bvar(0) else proof,
            ]),
          ),
          levels: const [],
        );
        return convert(
          [
            decl(
              'Foo.t',
              'theorem',
              pi(
                'n',
                c('Nat'),
                pi(
                  'x',
                  app(c('Foo.Two'), [bvar(0)]),
                  pi(
                    'y',
                    app(c('Foo.At'), [
                      bvar(1),
                      numeral(bvar(1), n: 1),
                      bvar(1),
                    ]),
                    c('True'),
                  ),
                ),
              ),
              levels: const [],
            ),
          ],
          [
            nat,
            ofNat,
            ofNatOfNat,
            t,
            zeroInstance(instance: true),
            two,
            decl('Foo.Two._proof_1', 'axiom', c('Nat'), levels: const []),
            decl(
              'Foo.At',
              'axiom',
              pi('n', c('Nat'), pi('x', tOf(bvar(0)), pi('m', c('Nat'), type))),
              levels: const [],
            ),
          ],
        );
      }

      expect(externOf(given(inNumeral: true), 'Foo.Two').value, isNotNull);
      expect(externOf(given(inNumeral: false), 'Foo.Two').value, isNull);
    });

    test('states one that mentions what the type does not', () {
      // `Foo.zero n m`: search at `T n` would not build it from `m`.
      expectStated(imported(0), 'OfNatOfNat(0){FooZero(n, m)}');
    });

    test('states one that is no instance', () {
      // A plain axiom, which search would not take.
      expectStated(
        imported(1, instance: false),
        'OfNatOfNat(0){FooZero(n, n)}',
      );
    });

    test('states one beside a competing local instance', () {
      // `z : OfNat (T n) 0`, which search at `T n` may take instead.
      expectStated(
        imported(1, competing: true),
        'OfNatOfNat(0){FooZero(n, n)}',
      );
    });
  });

  group("0.146.0: a module's definitions", () {
    final type = {
      'k': 'sort',
      'l': {
        'k': 'succ',
        'l': {'k': 'zero'},
      },
    };
    final nat = decl('Nat', 'inductive', type, levels: const []);
    final natToNat = pi('n', c('Nat'), c('Nat'));
    // def Foo.b (n : ℕ) : ℕ := n;  def Foo.a (n : ℕ) : ℕ := Foo.b n
    final b = decl(
      'Foo.b',
      'definition',
      natToNat,
      value: lam('n', c('Nat'), bvar(0)),
      levels: const [],
    );
    final a = decl(
      'Foo.a',
      'definition',
      natToNat,
      value: lam('n', c('Nat'), app(c('Foo.b'), [bvar(0)])),
      levels: const [],
    );

    /// That [m] reads back as itself, with no error.
    void expectReadsBack(ImportedModule m) {
      final outcome = importAndCheck(m);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.diagnostics.where((d) => d.isError), isEmpty);
    }

    test('are each imported after those they mention, under one name', () {
      // `Foo.a` first, as an export may have it: `Foo.b` was an extern too.
      final m = convert([a, b, trivial], [nat]);
      expect(m.definitions.map((d) => d.ref.name), ['b', 'a']);
      expect(m.externs.map((e) => e.leanName), isNot(contains('Foo.b')));
      expectReadsBack(m);
    });

    test('may be what an extern unfolds to', () {
      // `abbrev Foo.E (n : ℕ) : Type := Foo.T (Foo.b n)`: an `x : E n` is
      // passed where a `T (b n)` is expected.
      final e = decl(
        'Foo.E',
        'definition',
        pi('n', c('Nat'), type),
        value: lam(
          'n',
          c('Nat'),
          app(c('Foo.T'), [
            app(c('Foo.b'), [bvar(0)]),
          ]),
        ),
        levels: const [],
        reducible: true,
      );
      final m = convert(
        [
          e,
          b,
          decl(
            'Foo.t',
            'theorem',
            pi(
              'n',
              c('Nat'),
              pi(
                'x',
                app(c('Foo.E'), [bvar(0)]),
                app(c('Foo.P'), [
                  app(c('Foo.b'), [bvar(1)]),
                  bvar(0),
                ]),
              ),
            ),
            levels: const [],
          ),
        ],
        [
          nat,
          decl('Foo.T', 'axiom', pi('n', c('Nat'), type), levels: const []),
          decl(
            'Foo.P',
            'axiom',
            pi('n', c('Nat'), pi('x', app(c('Foo.T'), [bvar(0)]), prop)),
            levels: const [],
          ),
        ],
      );
      expect(externOf(m, 'Foo.E').value, isNotNull);
      expectReadsBack(m);
    });

    test('do not unfold at an instance that is an abstracted proof', () {
      // `Foo.At (R) [Law R] : Type`;
      // `def Foo.Of (R) : Type := @Foo.At R Foo.Of._proof_1`, as
      // `SMulMemClass.toModule'`: its `haveI` is by a lemma search does not
      // use, so `Foo.At R` alone is not what Lean has.
      final m = convert(
        [
          decl(
            'Foo.t',
            'theorem',
            // ∀ (R) [Law R], At R → Of R → True: `At` is imported.
            pi(
              'R',
              type,
              pi(
                'i',
                app(c('Foo.Law'), [bvar(0)]),
                pi(
                  'y',
                  app(c('Foo.At'), [bvar(1), bvar(0)]),
                  pi('x', app(c('Foo.Of'), [bvar(2)]), c('True')),
                ),
                'instImplicit',
              ),
            ),
            levels: const [],
          ),
        ],
        [
          decl(
            'Foo.Of',
            'definition',
            pi('R', type, type),
            value: lam(
              'R',
              type,
              app(c('Foo.At'), [
                bvar(0),
                app(c('Foo.Of._proof_1'), [bvar(0)]),
              ]),
            ),
            levels: const [],
          ),
          decl('Foo.Law', 'inductive', pi('R', type, prop), levels: const []),
          decl(
            'Foo.At',
            'axiom',
            pi(
              'R',
              type,
              pi('i', app(c('Foo.Law'), [bvar(0)]), type, 'instImplicit'),
            ),
            levels: const [],
          ),
        ],
      );
      expect(externOf(m, 'Foo.Of').value, isNull);
      expectReadsBack(m);
    });

    test("unfold where only an instance left to search is not imported", () {
      // `abbrev Foo.Dual (R) [Semi R] : Type := Foo.Map R R`, as
      // `StrongDual`: `Map`'s module over `R` is at an additive structure
      // (`Foo.toAdd R`) that nothing else mentions, and takes a proof Lean
      // abstracted, as `LinearMap.BilinMap`'s does.
      Map<String, Object?> semi(int r) => app(c('Foo.Semi'), [bvar(r)]);
      final toAdd = app(c('Foo.toAdd'), [bvar(1), bvar(0)]);
      final dual = decl(
        'Foo.Dual',
        'definition',
        pi('R', type, pi('i', semi(0), type, 'instImplicit')),
        value: lam(
          'R',
          type,
          lam(
            'i',
            semi(0),
            app(c('Foo.Map'), [
              bvar(1),
              bvar(1),
              bvar(0),
              toAdd,
              app(c('Foo.toMod'), [bvar(1), bvar(0), c('Foo.Dual._proof_1')]),
            ]),
            'instImplicit',
          ),
        ),
        levels: const [],
      );
      final mod = pi(
        'R',
        type,
        pi(
          'M',
          type,
          pi(
            'i',
            semi(1),
            pi('j', app(c('Foo.Add'), [bvar(1)]), type, 'instImplicit'),
            'instImplicit',
          ),
        ),
      );
      final map = pi(
        'R',
        type,
        pi(
          'M',
          type,
          pi(
            'i',
            semi(1),
            pi(
              'j',
              app(c('Foo.Add'), [bvar(1)]),
              pi(
                'm',
                app(c('Foo.Mod'), [bvar(3), bvar(2), bvar(1), bvar(0)]),
                type,
                'instImplicit',
              ),
              'instImplicit',
            ),
            'instImplicit',
          ),
        ),
      );
      // ∀ (R) [Semi R] (M) [Add M] [Mod R M], Map R M → Dual R → True
      final theorem = decl(
        'Foo.t',
        'theorem',
        pi(
          'R',
          type,
          pi(
            'i',
            semi(0),
            pi(
              'M',
              type,
              pi(
                'j',
                app(c('Foo.Add'), [bvar(0)]),
                pi(
                  'm',
                  app(c('Foo.Mod'), [bvar(3), bvar(1), bvar(2), bvar(0)]),
                  pi(
                    'f',
                    app(c('Foo.Map'), [
                      bvar(4),
                      bvar(2),
                      bvar(3),
                      bvar(1),
                      bvar(0),
                    ]),
                    pi('g', app(c('Foo.Dual'), [bvar(5), bvar(4)]), c('True')),
                  ),
                  'instImplicit',
                ),
                'instImplicit',
              ),
            ),
            'instImplicit',
          ),
        ),
        levels: const [],
      );
      final m = convert(
        [theorem],
        [
          dual,
          decl('Foo.Semi', 'inductive', pi('R', type, type), levels: const []),
          decl('Foo.Add', 'inductive', pi('M', type, type), levels: const []),
          decl('Foo.Mod', 'inductive', mod, levels: const []),
          decl('Foo.Map', 'axiom', map, levels: const []),
        ],
      );
      expect(externOf(m, 'Foo.Dual').value, isNotNull);
      expect(m.externs.map((e) => e.leanName), isNot(contains('Foo.toAdd')));
      expectReadsBack(m);
    });

    test('unfold beside a class that gives none of their instances '
        '(0.148.0)', () {
      // `abbrev Foo.Complex (α) [AddRightCancelSemigroup α] [One α] : Type :=
      // Foo.Shape α`, as `ChainComplex`: `One α` counted as a rival for the
      // shape's `Add α`, and the semigroup for its `One α`. The instance was
      // then stated, and `toAdd` is not imported.
      ImportedModule complexBeside(String rival) {
        Map<String, Object?> at(String cls, int i) => app(c(cls), [bvar(i)]);
        Map<String, Object?> telescope(
          Map<String, Object?> Function(
            String n,
            Object t,
            Object b, [
            String bi,
          ])
          binder,
          Object body,
        ) => binder(
          'α',
          type,
          binder(
            'i',
            at(rival, 0),
            binder('j', at('One', 1), body, 'instImplicit'),
            'instImplicit',
          ),
        );
        final toAdd = app(c('Foo.toAdd'), [bvar(2), bvar(1)]);
        return convert(
          [
            decl(
              'Foo.t',
              'theorem',
              telescope(
                pi,
                pi(
                  'x',
                  app(c('Foo.Complex'), [bvar(2), bvar(1), bvar(0)]),
                  // An unfolding mentions only what the import has.
                  pi(
                    'a',
                    at('Add', 3),
                    pi(
                      's',
                      app(c('Foo.Shape'), [bvar(4), bvar(0), bvar(2)]),
                      c('True'),
                    ),
                    'instImplicit',
                  ),
                ),
              ),
              levels: const [],
            ),
          ],
          [
            decl(
              'Foo.Complex',
              'definition',
              telescope(pi, type),
              value: telescope(
                lam,
                app(c('Foo.Shape'), [bvar(2), toAdd, bvar(0)]),
              ),
              levels: const [],
            ),
            decl('One', 'inductive', pi('α', type, type), levels: const []),
            decl('Add', 'inductive', pi('α', type, type), levels: const []),
            decl(rival, 'inductive', pi('α', type, type), levels: const []),
            decl(
              'Foo.Shape',
              'axiom',
              pi(
                'α',
                type,
                pi(
                  'a',
                  at('Add', 0),
                  pi('o', at('One', 1), type, 'instImplicit'),
                  'instImplicit',
                ),
              ),
              levels: const [],
            ),
          ],
        );
      }

      final m = complexBeside('AddRightCancelSemigroup');
      expect(externOf(m, 'Foo.Complex').value, isNotNull);
      expectReadsBack(m);
      // A class not known here may give the `1`.
      expect(
        externOf(complexBeside('AddMonoidWithOne'), 'Foo.Complex').value,
        isNull,
      );
    });
  });
}
