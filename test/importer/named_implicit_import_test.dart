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

/// Implicit arguments and instances as Mathlib's linear algebra has them
/// (since 0.137.0): an implicit after an explicit argument is given by name
/// (`LinearEquiv(σ){σ' := σ'}(M, M₂)`), a class's implicit is left out where
/// an argument's type gives it, and stated where nothing does.
void main() {
  /// A Lean constant node.
  Map<String, Object?> leanConst(String name) => {
    'k': 'const',
    'n': name,
    'ls': const <Object>[],
  };

  /// The Lean constant [name] applied to [args].
  Map<String, Object?> app(String name, List<Object> args) {
    Object e = leanConst(name);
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
  const prop = {
    'k': 'sort',
    'l': {'k': 'zero'},
  };
  final nat = leanConst('Nat');

  /// A constant of [kind] named [name] with Lean type [type].
  Map<String, Object?> decl(String name, String kind, Object type) => {
    'name': name,
    'kind': kind,
    'module': 'Foo',
    'levelParams': const <String>[],
    'type': type,
  };

  // class Foo.C (α : Type), class Foo.Link (a b : Nat) : Prop, and what
  // makes each known as a class, an instance binder.
  final classes = [
    decl('Foo.C', 'inductive', pis([('α', type, explicit)], type)),
    decl(
      'Foo.useC',
      'axiom',
      pis([
        ('α', type, explicit),
        ('i', app('Foo.C', [bvar(0)]), instance),
      ], prop),
    ),
    decl(
      'Foo.Link',
      'inductive',
      pis([('a', nat, explicit), ('b', nat, explicit)], prop),
    ),
    // Foo.E (σ : Nat) {σ' : Nat} [Foo.Link σ σ'] (M : Type) : Type, as
    // `LinearEquiv`.
    decl(
      'Foo.E',
      'axiom',
      pis([
        ('σ', nat, explicit),
        ("σ'", nat, implicit),
        ('i', app('Foo.Link', [bvar(1), bvar(0)]), instance),
        ('M', type, explicit),
      ], type),
    ),
    // Foo.H (M : Type) [Foo.C M] : Type, as `LinearMap`.
    decl(
      'Foo.H',
      'axiom',
      pis([
        ('M', type, explicit),
        ('i', app('Foo.C', [bvar(0)]), instance),
      ], type),
    ),
    // Foo.mk {M : Type} (m : M) : Foo.C M, an instance of an argument.
    decl(
      'Foo.mk',
      'axiom',
      pis([
        ('M', type, implicit),
        ('m', bvar(0), explicit),
      ], app('Foo.C', [bvar(1)])),
    ),
  ];

  ImportedModule convert(
    Map<String, Object?> statement,
    List<Map<String, Object?>> constants,
  ) => LeanToIr(
    LeanExport.fromJson({
      'version': 1,
      'module': 'Foo',
      'declarations': [decl('Foo.t', 'theorem', statement)],
      'constants': [decl('Nat', 'inductive', type), ...classes, ...constants],
    }),
    module: 'Imported',
  ).convert();

  /// The printed source of the import of [statement], which must read back
  /// with the same meaning.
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

  test('an implicit after an explicit argument is given by name', () {
    // ∀ (s t : Nat) [i : Link s t] (M : Type) (e : @E s t i M), e = e: only
    // the instance relates `t` to `s`.
    Map<String, Object?> e(int s) =>
        app('Foo.E', [bvar(s), bvar(s - 1), bvar(s - 2), bvar(s - 3)]);
    final source = readsBack(
      convert(
        pis([
          ('s', nat, explicit),
          ('t', nat, explicit),
          ('i', app('Foo.Link', [bvar(1), bvar(0)]), instance),
          ('M', type, explicit),
          ('e', e(3), explicit),
        ], app('Eq', [e(4), bvar(0), bvar(0)])),
        const [],
      ),
    );
    expect(source, contains("FooE(s){σ' := t}(M)"));
  });

  test('an implicit parameter that is a proof is a hypothesis', () {
    // Foo.sym {s t : Nat} {re : Link s t} (M : Type) (e : @E s t re M) : Nat,
    // as `LinearEquiv.symm`; ∀ …, sym M e = sym M e.
    final sym = decl(
      'Foo.sym',
      'axiom',
      pis([
        ('s', nat, implicit),
        ('t', nat, implicit),
        ('re', app('Foo.Link', [bvar(1), bvar(0)]), implicit),
        ('M', type, explicit),
        ('e', app('Foo.E', [bvar(3), bvar(2), bvar(1), bvar(0)]), explicit),
      ], nat),
    );
    final call = app('Foo.sym', [for (var i = 4; i >= 0; i--) bvar(i)]);
    final m = convert(
      pis([
        ('s', nat, explicit),
        ('t', nat, explicit),
        ('i', app('Foo.Link', [bvar(1), bvar(0)]), instance),
        ('M', type, explicit),
        ('e', app('Foo.E', [bvar(3), bvar(2), bvar(1), bvar(0)]), explicit),
      ], app('Eq', [nat, call, call])),
      [sym],
    );
    final extern = m.externs.singleWhere((e) => e.leanName == 'Foo.sym');
    expect(extern.params[2].kind, ContextKind.hypothesis);
    readsBack(m);
  });

  test("a class's implicit an argument's type gives is left out", () {
    // Foo.size {M : Type} {c : C M} (h : @H M c) : Nat, as `LinearMap.comp`'s
    // `{module_M₂}`, which its result does not mention; at an instance built
    // from an argument too, which no search is made for.
    final size = decl(
      'Foo.size',
      'axiom',
      pis([
        ('M', type, implicit),
        ('c', app('Foo.C', [bvar(0)]), implicit),
        ('h', app('Foo.H', [bvar(1), bvar(0)]), explicit),
      ], nat),
    );
    final local = app('Foo.size', [bvar(2), bvar(1), bvar(0)]);
    final m = convert(
      pis([
        ('M', type, explicit),
        ('c', app('Foo.C', [bvar(0)]), instance),
        ('h', app('Foo.H', [bvar(1), bvar(0)]), explicit),
      ], app('Eq', [nat, local, local])),
      [size],
    );
    expect(
      const IrPrinter().term(m.theorems.single.statement),
      contains('FooSize(M, _, h)'),
    );
    readsBack(m);

    final built = app('Foo.size', [
      bvar(2),
      app('Foo.mk', [bvar(2), bvar(1)]),
      bvar(0),
    ]);
    final n = convert(
      pis([
        ('M', type, explicit),
        ('m', bvar(0), explicit),
        (
          'h',
          app('Foo.H', [
            bvar(1),
            app('Foo.mk', [bvar(1), bvar(0)]),
          ]),
          explicit,
        ),
      ], app('Eq', [nat, built, built])),
      [size],
    );
    expect(
      const IrPrinter().term(n.theorems.single.statement),
      contains('FooSize(M, _, h)'),
    );
    readsBack(n);
  });

  test('…and one nothing gives is named beside the instances stated', () {
    // Foo.both {M N : Type} [C M] {c : C N} : @H N c, as
    // `LinearEquiv.instEquivLike`; ∀ M (m : M) N [c : C N], Q (@both M N (mk
    // m) c), where Q {T : Type} (x : T) : Prop.
    final both = decl(
      'Foo.both',
      'axiom',
      pis([
        ('M', type, implicit),
        ('N', type, implicit),
        ('i', app('Foo.C', [bvar(1)]), instance),
        ('c', app('Foo.C', [bvar(1)]), implicit),
      ], app('Foo.H', [bvar(2), bvar(0)])),
    );
    final q = decl(
      'Foo.Q',
      'axiom',
      pis([('T', type, implicit), ('x', bvar(0), explicit)], prop),
    );
    // Under M, m, N, c.
    final m = convert(
      pis(
        [
          ('M', type, explicit),
          ('m', bvar(0), explicit),
          ('N', type, explicit),
          ('c', app('Foo.C', [bvar(0)]), instance),
        ],
        app('Foo.Q', [
          app('Foo.H', [bvar(1), bvar(0)]),
          app('Foo.both', [
            bvar(3),
            bvar(1),
            app('Foo.mk', [bvar(3), bvar(2)]),
            bvar(0),
          ]),
        ]),
      ),
      [both, q],
    );
    expect(readsBack(m), contains('FooBoth{FooMk(m), c := '));
  });

  test("an instance a statement's `let` gives is stated", () {
    // ∀ M (m : M), let x : C M := mk m; useC M x, as `RingHom.smul_toAlgebra`:
    // it read `FooUseC(M)`, its instance left to search.
    final m = convert(
      pis(
        [('M', type, explicit), ('m', bvar(0), explicit)],
        {
          'k': 'let',
          'n': 'x',
          't': app('Foo.C', [bvar(1)]),
          'v': app('Foo.mk', [bvar(1), bvar(0)]),
          'b': app('Foo.useC', [bvar(2), bvar(0)]),
        },
      ),
      const [],
    );
    expect(readsBack(m), contains('FooUseC(M){FooMk(m)}'));
  });

  test('…unless it is a proof', () {
    // ∀ (s t : Nat) (h : Link t s), let x : Link s t := flip h; useL s t x.
    final link = [bvar(1), bvar(0)];
    final m = convert(
      pis(
        [
          ('s', nat, explicit),
          ('t', nat, explicit),
          ('h', app('Foo.Link', [bvar(0), bvar(1)]), explicit),
        ],
        {
          'k': 'let',
          'n': 'x',
          't': app('Foo.Link', [bvar(2), bvar(1)]),
          'v': app('Foo.flip', [bvar(2), bvar(1), bvar(0)]),
          'b': app('Foo.useL', [bvar(3), bvar(2), bvar(0)]),
        },
      ),
      [
        decl(
          'Foo.flip',
          'theorem',
          pis([
            ('s', nat, implicit),
            ('t', nat, implicit),
            ('h', app('Foo.Link', [bvar(0), bvar(1)]), explicit),
          ], app('Foo.Link', [bvar(2), bvar(1)])),
        ),
        decl(
          'Foo.useL',
          'axiom',
          pis([
            ('s', nat, explicit),
            ('t', nat, explicit),
            ('i', app('Foo.Link', link), instance),
          ], prop),
        ),
      ],
    );
    expect(m.theorems, isEmpty);
    expect('${m.problems}', contains('an instance the statement itself gives'));
  });

  test("a class's instance by another's at `DomMulAct M` is refused", () {
    // Search finds `DomMulAct`'s own instance, which Lean does not see as
    // equal: ∀ M [s : S (DomMulAct M)], useC (DomMulAct M) (S.toC _ s).
    final m = convert(
      pis(
        [
          ('M', type, explicit),
          (
            's',
            app('Foo.S', [
              app('DomMulAct', [bvar(0)]),
            ]),
            instance,
          ),
        ],
        app('Foo.useC', [
          app('DomMulAct', [bvar(1)]),
          app('Foo.S.toC', [
            app('DomMulAct', [bvar(1)]),
            bvar(0),
          ]),
        ]),
      ),
      [
        decl('DomMulAct', 'axiom', pis([('M', type, explicit)], type)),
        decl('Foo.S', 'inductive', pis([('α', type, explicit)], type)),
        decl(
          'Foo.S.toC',
          'axiom',
          pis([
            ('α', type, implicit),
            ('self', app('Foo.S', [bvar(0)]), instance),
          ], app('Foo.C', [bvar(1)])),
        ),
      ],
    );
    expect(m.theorems, isEmpty);
    expect('${m.problems}', contains('search finds another before'));
  });
}
