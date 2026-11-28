// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:convert';
import 'dart:io';

import 'package:prooflang/prooflang.dart';
import 'package:prooflang/src/importer/ir_to_prooflang.dart';
import 'package:prooflang/src/importer/lean_export.dart';
import 'package:prooflang/src/importer/lean_to_ir.dart';
import 'package:test/test.dart';

import '../semantics/support.dart';

/// Converting Lean's exported `Expr`s into ProofLang IR. The fixture is the
/// real output of `lib/src/importer/ProofLangExport.lean` for Mathlib v4.36.0's
/// `Nat.exists_infinite_primes`.
void main() {
  late LeanExport export;
  late ImportedModule imported;

  setUp(() {
    export = LeanExport.fromJson(
      jsonDecode(
        File('test/importer/fixtures/exists_infinite_primes.json')
            .readAsStringSync(),
      ) as Map<String, Object?>,
    );
    imported = LeanToIr(export, module: 'Imported').convert();
  });

  test('reads the exporter output', () {
    expect(export.module, 'Mathlib.Data.Nat.Prime.Infinite');
    final d = export.declarations.single;
    expect(d.name, 'Nat.exists_infinite_primes');
    expect(d.kind, 'theorem');
    expect(d.range!.line, 33);
    expect(
      export.constants['Nat.Prime']!.module,
      'Mathlib.Data.Nat.Prime.Defs',
    );
  });

  test('converts without problems', () {
    expect(imported.problems, isEmpty);
    expect(imported.theorems, hasLength(1));
  });

  test('a constant the prelude provides maps to it, with no extern', () {
    // `Nat.Prime` is the std `Prime` (NumberTheory prelude).
    expect(imported.externs, isEmpty);
  });

  test('foreign constants become externs; core logic does not', () {
    Map<String, Object?> nat() => {'k': 'const', 'n': 'Nat', 'ls': []};
    final foreign = LeanExport.fromJson({
      'version': 1,
      'module': 'Foo.Thms',
      'declarations': [
        {
          'name': 'Foo.all_big',
          'kind': 'theorem',
          'levelParams': <String>[],
          'type': {
            'k': 'pi',
            'n': 'n',
            'bi': 'default',
            't': nat(),
            'b': {
              'k': 'app',
              'f': {'k': 'const', 'n': 'Foo.Big', 'ls': []},
              'a': {'k': 'bvar', 'i': 0},
            },
          },
        },
      ],
      'constants': [
        {
          'name': 'Nat',
          'kind': 'inductive',
          'module': 'Init.Prelude',
          'levelParams': <String>[],
          'type': {
            'k': 'sort',
            'l': {
              'k': 'succ',
              'l': {'k': 'zero'},
            },
          },
        },
        {
          'name': 'Foo.Big',
          'kind': 'definition',
          'module': 'Foo.Defs',
          'levelParams': <String>[],
          'type': {
            'k': 'pi',
            'n': 'n',
            'bi': 'default',
            't': nat(),
            'b': {
              'k': 'sort',
              'l': {'k': 'zero'},
            },
          },
        },
      ],
    });
    final r = LeanToIr(foreign, module: 'Imported').convert();
    expect(r.problems, isEmpty);
    final ext = r.externs.single;
    expect(ext.ref.name, 'FooBig');
    expect(ext.leanName, 'Foo.Big');
    expect(ext.leanModule, 'Foo.Defs');
    expect(const IrPrinter().context(ext.params).$1, 'n: ℕ');
    expect(ext.type, IrSort.prop);
  });

  group('definitions and implicit parameters', () {
    // Small hand-written exports in the exporter's format.
    Map<String, Object?> c(String n) => {'k': 'const', 'n': n, 'ls': []};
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
    final nat = c('Nat');
    final type1 = {
      'k': 'sort',
      'l': {
        'k': 'succ',
        'l': {'k': 'zero'},
      },
    };
    final prop = {
      'k': 'sort',
      'l': {'k': 'zero'},
    };
    Map<String, Object?> add(Object a, Object b) =>
        app(c('HAdd.hAdd'), [nat, nat, nat, c('instHAdd'), a, b]);
    Map<String, Object?> eq(Object t, Object a, Object b) =>
        app(c('Eq'), [t, a, b]);
    Map<String, Object?> decl(
      String name,
      String kind,
      Object type, [
      Object? value,
    ]) => {
      'name': name,
      'kind': kind,
      'module': 'Foo',
      'levelParams': <String>[],
      'type': type,
      'value': ?value,
    };

    ImportedModule convert(List<Object> decls, List<Object> constants) =>
        LeanToIr(
          LeanExport.fromJson({
            'version': 1,
            'module': 'Foo',
            'declarations': decls,
            'constants': [decl('Nat', 'inductive', type1), ...constants],
          }),
          module: 'Imported',
        ).convert();

    test('a definition with a convertible body is a definition', () {
      // def Foo.double (n : ℕ) : ℕ := n + n ; theorem Foo.d (n) : double n = n + n
      final m = convert([
        decl(
          'Foo.double',
          'definition',
          pi('n', nat, nat),
          lam('n', nat, add(bvar(0), bvar(0))),
        ),
        decl(
          'Foo.d',
          'theorem',
          pi(
            'n',
            nat,
            eq(nat, app(c('Foo.double'), [bvar(0)]), add(bvar(0), bvar(0))),
          ),
        ),
      ], const []);
      expect(m.problems, isEmpty);
      expect(m.externs, isEmpty);
      final d = m.definitions.single;
      expect(d.ref.name, 'double');
      // The theorem refers to the imported definition, not to an extern.
      final printed = const ImportPrinter().print(m);
      expect(printed, contains('definition double(n ∈ ℕ) → ℕ: n + n'));
      expect(printed, contains('theorem d(n ∈ ℕ): double(n) = n + n'));
      // The self-check: re-elaborating gives the imported hashes.
      final again = compileSources({'proj/Imported.prooflang': printed});
      expectClean(again);
      final h = moduleNamed(again, 'Imported').hashes;
      expect(h[d.ref], m.hashes[d.ref]);
      expect(h[m.theorems.single.ref], m.hashes[m.theorems.single.ref]);
    });

    test('a body using compiled recursion falls back to an extern', () {
      final m = convert([
        decl(
          'Foo.r',
          'definition',
          pi('n', nat, nat),
          lam('n', nat, app(c('Nat.rec'), [bvar(0)])),
        ),
      ], const []);
      expect(m.definitions, isEmpty);
      expect(m.externs.single.leanName, 'Foo.r');
    });

    test('an implicit parameter stays implicit, and calls omit it', () {
      // def Foo.idf {α : Type} (a : α) : α ; theorem Foo.t (n : ℕ) : Foo.idf n = n
      final idf = decl(
        'Foo.idf',
        'definition',
        pi('α', type1, pi('a', bvar(0), bvar(1)), 'implicit'),
      );
      final m = convert(
        [
          decl(
            'Foo.t',
            'theorem',
            pi('n', nat, eq(nat, app(c('Foo.idf'), [nat, bvar(0)]), bvar(0))),
          ),
        ],
        [idf],
      );
      expect(m.problems, isEmpty);
      final ext = m.externs.single;
      expect(ext.params.first.binder.info, BinderInfo.implicit);
      final printed = const ImportPrinter().print(m);
      expect(printed, contains('extern FooIdf({α: Type}, a: α) → α = Foo.idf'));
      expect(printed, contains('theorem t(n ∈ ℕ): FooIdf(n) = n'));
      final again = compileSources({'proj/Imported.prooflang': printed});
      expectClean(again);
      expect(
        moduleNamed(again, 'Imported').hashes[m.theorems.single.ref],
        m.hashes[m.theorems.single.ref],
      );
    });

    test('an instance parameter is hidden in calls and a hole in the IR', () {
      // def Foo.big {α : Type} [inst : Preorder α] (a : α) : Prop ;
      // theorem Foo.t (n : ℕ) : Foo.big n  (Lean: @Foo.big ℕ instPreorderNat n)
      final big = decl(
        'Foo.big',
        'definition',
        pi(
          'α',
          type1,
          pi(
            'inst',
            app(c('Preorder'), [bvar(0)]),
            pi('a', bvar(1), prop),
            'instImplicit',
          ),
          'implicit',
        ),
      );
      final m = convert(
        [
          decl(
            'Foo.t',
            'theorem',
            pi(
              'n',
              nat,
              app(c('Foo.big'), [nat, c('instPreorderNat'), bvar(0)]),
            ),
          ),
        ],
        [big],
      );
      expect(m.problems, isEmpty);
      // No extern for the concrete instance: it is not part of the meaning.
      expect(m.externs.map((e) => e.leanName), ['Foo.big']);
      final printed = const ImportPrinter().print(m);
      expect(printed, contains('theorem t(n ∈ ℕ): FooBig(n)'));
      final again = compileSources({'proj/Imported.prooflang': printed});
      expectClean(again);
      expect(
        moduleNamed(again, 'Imported').hashes[m.theorems.single.ref],
        m.hashes[m.theorems.single.ref],
      );
    });

    test(
      'a hypothesis parameter depending on earlier ones is a hypothesis',
      () {
        // def Foo.f (p : ℕ → Prop) (x : ℕ) (h : p x) : ℕ := x
        final m = convert([
          decl(
            'Foo.f',
            'definition',
            pi(
              'p',
              pi('a', nat, prop),
              pi('x', nat, pi('h', app(bvar(1), [bvar(0)]), nat)),
            ),
            lam(
              'p',
              pi('a', nat, prop),
              lam('x', nat, lam('h', app(bvar(1), [bvar(0)]), bvar(1))),
            ),
          ),
        ], const []);
        expect(m.problems, isEmpty);
        final f = m.definitions.single;
        expect(f.params.map((e) => e.kind), [
          ContextKind.variable,
          ContextKind.variable,
          ContextKind.hypothesis,
        ]);
        final again = compileSources({
          'proj/Imported.prooflang': const ImportPrinter().print(m),
        });
        expectClean(again);
        expect(moduleNamed(again, 'Imported').hashes[f.ref], m.hashes[f.ref]);
      },
    );

    test('an instance parameter of a non-prelude class is reported', () {
      final weird = decl(
        'Foo.w',
        'definition',
        pi('i', c('Foo.MyClass'), prop, 'instImplicit'),
      );
      final m = convert(
        [
          decl('Foo.t', 'theorem', app(c('Foo.w'), [c('Foo.inst')])),
        ],
        [weird, decl('Foo.MyClass', 'definition', type1)],
      );
      expect(m.theorems, isEmpty);
      expect(m.problems.single.message, contains('instance parameter'));
    });
  });

  test('the statement reads as ProofLang mathematics', () {
    final t = imported.theorems.single;
    expect(t.ref.name, 'exists_infinite_primes');
    expect(
      const IrPrinter().sequent(t.context, t.statement),
      'n: ℕ ⊢ ∃ p: ℕ: n ≤ p ∧ Prime(p)',
    );
  });

  test('the proof cites the original Lean theorem', () {
    final proof = imported.theorems.single.proof as IrTacticProof;
    expect(proof.text, 'exact @Nat.exists_infinite_primes n');
    expect(imported.origins.values.single, 'Nat.exists_infinite_primes');
  });

  test('identity: same hash as the elaborated ProofLang it means', () {
    // What a person would write for this theorem. If the importer and the
    // elaborator agree on its meaning, the semantic hashes are equal —
    // with the prelude's `Prime`, and equally with an extern naming the
    // same Lean constant (it takes the std identity).
    String hashOfDecl(
      Iterable<IrDecl> decls,
      Map<ConstRef, String> hashes,
      String name,
    ) => hashes[decls.firstWhere((d) => d.ref.name == name).ref]!;
    final importedHash = hashOfDecl(
      imported.theorems,
      imported.hashes,
      'exists_infinite_primes',
    );
    for (final source in [
      'theorem exists_infinite_primes(n ∈ ℕ): ∃ p ∈ ℕ: n ≤ p ∧ Prime(p)\n',
      'extern NatPrime(p ∈ ℕ) → Prop = Nat.Prime '
          'from Mathlib.Data.Nat.Prime.Defs\n'
          'theorem exists_infinite_primes(n ∈ ℕ): '
          '∃ p ∈ ℕ: n ≤ p ∧ NatPrime(p)\n',
    ]) {
      final c = compileOne(source);
      // The theorem has no proof here: that is an info, not an error.
      expectClean(c);
      final m = moduleNamed(c, 'M');
      expect(
        hashOfDecl(m.decls, m.hashes, 'exists_infinite_primes'),
        importedHash,
        reason: source,
      );
    }
  });

  test('unsupported forms are reported, not approximated', () {
    final weird = LeanExport.fromJson({
      'version': 1,
      'module': 'X',
      'declarations': [
        {
          'name': 'X.poly',
          'kind': 'theorem',
          'levelParams': ['u'],
          'type': {
            'k': 'sort',
            'l': {'k': 'zero'},
          },
        },
        {
          'name': 'X.def',
          'kind': 'definition',
          'levelParams': <String>[],
          'type': {
            'k': 'sort',
            'l': {'k': 'zero'},
          },
        },
      ],
      'constants': <Object>[],
    });
    final r = LeanToIr(weird, module: 'X').convert();
    expect(r.theorems, isEmpty);
    expect(r.problems.map((p) => p.message), ['universe-polymorphic theorems']);
    // A definition exported without its body is still importable, as an
    // extern (its type is known; its body is not).
    expect(r.externs.single.leanName, 'X.def');
  });

  test('a newer exporter format is refused', () {
    expect(() => LeanExport.fromJson({'version': 99}), throwsFormatException);
  });
}
