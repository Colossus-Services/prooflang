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

/// The importer keeps Lean's `outParam` on an extern's output parameters
/// (since 0.95.0), `α: outParam(Sort(u))`, and reads everything else as
/// before: an instance binder wrapped in it is still its class, a later
/// binder headed by a marked one is still read by the unmarked type, and
/// `semiOutParam` is no output.
void main() {
  /// A Lean constant node.
  Map<String, Object?> leanConst(String name) => {
    'k': 'const',
    'n': name,
    'ls': const <Object>[],
  };

  /// [fn] applied to [args].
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

  const type1 = {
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

  /// `mark T`.
  Map<String, Object?> marked(String mark, Object type) =>
      app(leanConst(mark), [type]);

  ImportedModule convert(
    List<Map<String, Object?>> declarations,
    List<Map<String, Object?>> constants,
  ) => LeanToIr(
    LeanExport.fromJson({
      'version': 1,
      'module': 'Foo',
      'declarations': declarations,
      'constants': [
        decl('Nat', 'inductive', type1),
        decl('Nat.zero', 'definition', nat),
        decl('outParam', 'definition', pi('α', type1, type1)),
        decl('semiOutParam', 'definition', pi('α', type1, type1)),
        ...constants,
      ],
    }),
    module: 'Imported',
  ).convert();

  void expectReadsBack(ImportedModule m) {
    expect(m.problems, isEmpty);
    final outcome = importAndCheck(m);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(
      outcome.diagnostics.where((d) => d.isError),
      isEmpty,
      reason: outcome.source,
    );
  }

  // `Foo.C (α : mark Type) (β : Type) : Type`, and a theorem using it:
  // `∀ (β : Type) (c : Foo.C Nat β), c = c`.
  List<Map<String, Object?>> classAndUse(String mark) => [
    decl(
      'Foo.C',
      'inductive',
      pi('α', marked(mark, type1), pi('β', type1, type1)),
    ),
  ];
  final useOfClass = decl(
    'Foo.t',
    'theorem',
    pi(
      'β',
      type1,
      pi(
        'c',
        app(leanConst('Foo.C'), [nat, bvar(0)]),
        app(leanConst('Eq'), [
          app(leanConst('Foo.C'), [nat, bvar(1)]),
          bvar(0),
          bvar(0),
        ]),
      ),
    ),
  );

  test('an output parameter keeps its mark, and reads back', () {
    final m = convert([useOfClass], classAndUse('outParam'));
    final c = m.externs.singleWhere((e) => e.leanName == 'Foo.C');
    expect(
      const IrPrinter().term(c.params.first.binder.type),
      startsWith('outParam('),
    );
    expectReadsBack(m);
  });

  test('semiOutParam is no output: its mark is erased', () {
    final m = convert([useOfClass], classAndUse('semiOutParam'));
    final c = m.externs.singleWhere((e) => e.leanName == 'Foo.C');
    expect(
      const IrPrinter().term(c.params.first.binder.type),
      isNot(contains('OutParam')),
    );
    expectReadsBack(m);
  });

  test('an instance binder wrapped in outParam is still its class', () {
    // `Foo.Tor (α : Type) [inst : outParam (Foo.G α)] : Type`, as
    // Mathlib's `AddTorsor`'s `[outParam <| AddGroup G]`, and a theorem
    // using it at an instance in scope.
    final g = decl('Foo.G', 'inductive', pi('α', type1, type1));
    final tor = decl(
      'Foo.Tor',
      'inductive',
      pi(
        'α',
        type1,
        pi(
          'inst',
          marked('outParam', app(leanConst('Foo.G'), [bvar(0)])),
          type1,
          'instImplicit',
        ),
      ),
    );
    final t = decl(
      'Foo.t',
      'theorem',
      pi(
        'α',
        type1,
        pi(
          'i',
          app(leanConst('Foo.G'), [bvar(0)]),
          pi(
            'x',
            app(leanConst('Foo.Tor'), [bvar(1), bvar(0)]),
            app(leanConst('Eq'), [
              app(leanConst('Foo.Tor'), [bvar(2), bvar(1)]),
              bvar(0),
              bvar(0),
            ]),
          ),
          'instImplicit',
        ),
      ),
    );
    final m = convert([t], [g, tor]);
    expect(m.theorems, hasLength(1), reason: '${m.problems}');
    expectReadsBack(m);
  });

  test("outParam in an instance binder makes a class's output no instance "
      '(0.148.0)', () {
    // `[_ : outParam (Foo.G α)]` once made `outParam` itself a class, so
    // `{FC : outParam Type}` was one's instance, left to search, and read
    // back as another term (`CategoryTheory.forget C`'s).
    final g = decl('Foo.G', 'inductive', pi('α', type1, type1));
    final tor = decl(
      'Foo.Tor',
      'inductive',
      pi(
        'α',
        type1,
        pi(
          'inst',
          marked('outParam', app(leanConst('Foo.G'), [bvar(0)])),
          type1,
          'instImplicit',
        ),
      ),
    );
    final forget = decl(
      'Foo.forget',
      'definition',
      pi('FC', marked('outParam', type1), type1, 'implicit'),
    );
    final t = decl(
      'Foo.t',
      'theorem',
      pi(
        'α',
        type1,
        pi(
          'i',
          app(leanConst('Foo.G'), [bvar(0)]),
          pi(
            'x',
            app(leanConst('Foo.Tor'), [bvar(1), bvar(0)]),
            pi(
              'y',
              app(leanConst('Foo.forget'), [nat]),
              app(leanConst('Eq'), [
                app(leanConst('Foo.forget'), [nat]),
                bvar(0),
                bvar(0),
              ]),
            ),
          ),
          'instImplicit',
        ),
      ),
    );
    final m = convert([t], [g, tor, forget]);
    expect(m.theorems, hasLength(1), reason: '${m.problems}');
    final forgetful = m.externs.singleWhere((e) => e.leanName == 'Foo.forget');
    expect(
      appSpine(m.theorems.single.context.last.binder.type),
      isA<(IrTerm, List<IrTerm>)>()
          .having((s) => s.$1, 'head', IrConst(forgetful.ref))
          .having((s) => s.$2, 'arguments', [Prelude.nat.term]),
    );
    // Its text names it, as nothing else gives it.
    final outcome = checkDroppingMismatches(m, importAndCheck, bulk: true);
    expect(outcome.ok, isTrue, reason: outcome.source);
    expect(outcome.source, contains('FooForget{FC := ℕ}'));
  });

  test('a later binder headed by a marked one is still a hypothesis', () {
    // `Foo.q {r : outParam (Nat → Nat → Prop)} (h : r 0 0) : Prop`, as
    // Mathlib's `RelHomClass.map_rel`'s `r`.
    final relType = pi('a', nat, pi('b', nat, prop));
    final q = decl(
      'Foo.q',
      'definition',
      pi(
        'r',
        marked('outParam', relType),
        pi(
          'h',
          app(bvar(0), [leanConst('Nat.zero'), leanConst('Nat.zero')]),
          prop,
        ),
        'implicit',
      ),
    );
    final t = decl(
      'Foo.t',
      'theorem',
      pi(
        'r',
        relType,
        pi(
          'h',
          app(bvar(0), [leanConst('Nat.zero'), leanConst('Nat.zero')]),
          app(leanConst('Foo.q'), [bvar(1), bvar(0)]),
        ),
      ),
    );
    final m = convert([t], [q]);
    final extern = m.externs.singleWhere((e) => e.leanName == 'Foo.q');
    expect(extern.params.last.kind, ContextKind.hypothesis);
    expectReadsBack(m);
  });
}
