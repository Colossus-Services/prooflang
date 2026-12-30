// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:convert';
import 'dart:io';

import 'package:prooflang/prooflang.dart';
import 'package:prooflang/src/cli/import_command.dart';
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

    test('a known polymorphic extern converts back only at its own '
        'implicit arguments (0.36.0)', () {
      // As `@SupSet.sSup ℝ Real.instSupSet S` is `Sup(S)`: here `@Foo.sup ℕ
      // Foo.inst n` is the project's `Sup(n)`. Another instance (a forged
      // certificate's, built inline or named otherwise) is another
      // statement, and the theorem does not convert.
      const sup = ConstRef('Proj', 'Sup');
      ImportedModule withInstance(String instance) => LeanToIr(
        LeanExport.fromJson({
          'version': 1,
          'module': 'Foo',
          'declarations': [
            decl(
              'Foo.t',
              'theorem',
              pi(
                'n',
                nat,
                eq(
                  nat,
                  app(c('Foo.sup'), [nat, c(instance), bvar(0)]),
                  bvar(0),
                ),
              ),
            ),
          ],
          'constants': [decl('Nat', 'inductive', type1)],
        }),
        module: 'Imported',
        knownConstants: const {'Foo.sup': sup},
        knownHash: (_) => 'hash-of-Sup',
        knownImplicitArguments: const {
          'Foo.sup': ['Nat', 'Foo.inst'],
        },
      ).convert();

      final ok = withInstance('Foo.inst');
      expect(ok.theorems, hasLength(1), reason: '${ok.problems}');
      final statement = ok.theorems.single.statement;
      // `Sup(n) = n`: the extern applied to `n` alone.
      expect(
        (statement as IrBinary).left,
        isA<IrApp>()
            .having((a) => a.fn, 'fn', const IrConst(sup))
            .having((a) => a.arg, 'arg', isA<IrBVar>()),
      );
      final forged = withInstance('Foo.other');
      expect(forged.theorems, isEmpty);
      expect(forged.problems.join(), contains('other implicit arguments'));
    });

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

    test('a non-prelude class becomes an `extern class`', () {
      // `Foo.w [i : Foo.MyClass] : Prop`: the class is not in the prelude,
      // so it is imported as an extern marked as a class, and the instance
      // parameter stays an instance binder (hidden in calls).
      final w = decl(
        'Foo.w',
        'definition',
        pi('i', c('Foo.MyClass'), prop, 'instImplicit'),
      );
      final m = convert(
        [
          decl('Foo.t', 'theorem', app(c('Foo.w'), [c('Foo.inst')])),
        ],
        [
          w,
          decl('Foo.MyClass', 'definition', type1),
          decl('Foo.inst', 'definition', c('Foo.MyClass')),
        ],
      );
      expect(m.problems, isEmpty);
      final cls = m.externs.firstWhere((e) => e.leanName == 'Foo.MyClass');
      expect(cls.isClass, isTrue);
      expect(
        m.externs
            .where((e) => e.leanName != 'Foo.MyClass')
            .map((e) => e.isClass),
        everyElement(isFalse),
      );
      final printed = const ImportPrinter().print(m);
      expect(printed, contains('extern class FooMyClass → Type'));
    });

    test('a universe-polymorphic theorem converts, printing Type(u)', () {
      // theorem Foo.refl.{u} (α : Type u) (a : α) : a = a
      final typeU = {
        'k': 'sort',
        'l': {
          'k': 'succ',
          'l': {'k': 'param', 'n': 'u'},
        },
      };
      final m = convert([
        {
          ...decl(
            'Foo.refl',
            'theorem',
            pi('α', typeU, pi('a', bvar(0), eq(bvar(1), bvar(0), bvar(0)))),
          ),
          'levelParams': ['u'],
        },
      ], []);
      expect(m.problems, isEmpty);
      final printed = const ImportPrinter().print(m);
      expect(printed, contains('theorem refl(α: Type(u), a: α): a = a'));
      // The printed form re-elaborates to the same meaning.
      final again = compileSources({'proj/Imported.prooflang': printed});
      expectClean(again);
      final t = m.theorems.single;
      expect(moduleNamed(again, 'Imported').hashes[t.ref], m.hashes[t.ref]);
    });

    test('a Lean `let` converts by substituting its value', () {
      // theorem Foo.l (n : ℕ) : let x := n + n; x = x
      final m = convert([
        decl(
          'Foo.l',
          'theorem',
          pi('n', nat, {
            'k': 'let',
            'n': 'x',
            't': nat,
            'v': add(bvar(0), bvar(0)),
            'b': eq(nat, bvar(0), bvar(0)),
          }),
        ),
      ], []);
      expect(m.problems, isEmpty);
      final t = m.theorems.single;
      expect(
        const IrPrinter().sequent(t.context, t.statement),
        'n: ℕ ⊢ n + n = n + n',
      );
    });

    test('a disambiguating number goes before trailing primes', () {
      // Two theorems whose last segment is `p'`: the second is `p_2'`
      // (`p'_2` is not an identifier: primes must end it).
      final stmt = pi('n', nat, eq(nat, bvar(0), bvar(0)));
      final m = convert([
        decl("Foo.p'", 'theorem', stmt),
        decl("Foo.Bar.p'", 'theorem', stmt),
      ], []);
      expect(m.theorems.map((t) => t.ref.name), ["p'", "p_2'"]);
      expectClean(
        compileSources({
          'proj/Imported.prooflang': const ImportPrinter().print(m),
        }),
      );
    });

    test('without drops declarations and, transitively, their users', () {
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
        decl('Foo.e', 'theorem', pi('n', nat, eq(nat, bvar(0), bvar(0)))),
      ], []);
      expect(m.definitions, hasLength(1));
      final r = m.without({m.definitions.single.ref.name}, 'rejected');
      expect(r.definitions, isEmpty);
      // `d` mentions `double`; `e` does not.
      expect(r.theorems.map((t) => t.ref.name), ['e']);
      expect(r.problems.map((p) => (p.declaration, p.message)), [
        ('Foo.double', 'rejected'),
        // Since 0.61.0 with its own cause.
        ('Foo.d', 'it depends on Foo.double, which was not imported'),
      ]);
      expect(r.origins.keys.map((k) => k.name), isNot(contains('d')));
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
    // `_root_.`: the generated theorem may share the original's last name.
    expect(proof.text, 'exact @_root_.Nat.exists_infinite_primes n');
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

  test('|x| and casts read back as ProofLang writes them (0.23.0)', () {
    // `∀ n : ℕ, |(↑n : ℝ)| = ↑n`, as Lean elaborates it: `@abs ℝ
    // Real.lattice Real.instAddGroup (@Nat.cast ℝ Real.instNatCast n)`.
    Map<String, Object?> c(String n) => {'k': 'const', 'n': n, 'ls': []};
    Map<String, Object?> app(Object f, List<Object> args) {
      var e = f as Map<String, Object?>;
      for (final a in args) {
        e = {'k': 'app', 'f': e, 'a': a};
      }
      return e;
    }

    final n = {'k': 'bvar', 'i': 0};
    final cast = app(
      {
        'k': 'const',
        'n': 'Nat.cast',
        'ls': [
          {'k': 'zero'},
        ],
      },
      [c('Real'), c('Real.instNatCast'), n],
    );
    final abs = app(
      {
        'k': 'const',
        'n': 'abs',
        'ls': [
          {'k': 'zero'},
        ],
      },
      [c('Real'), c('Real.lattice'), c('Real.instAddGroup'), cast],
    );
    final eq = app(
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
      [c('Real'), abs, cast],
    );
    Map<String, Object?> type(int level) => {
      'k': 'sort',
      'l': level == 0
          ? {'k': 'zero'}
          : {
              'k': 'succ',
              'l': {'k': 'zero'},
            },
    };
    final export = LeanExport.fromJson({
      'version': 1,
      'module': 'X',
      'declarations': [
        {
          'name': 'X.abs_cast',
          'kind': 'theorem',
          'levelParams': <String>[],
          'type': {
            'k': 'pi',
            'n': 'n',
            'bi': 'default',
            't': c('Nat'),
            'b': eq,
          },
        },
      ],
      'constants': [
        for (final name in ['Nat', 'Real'])
          {
            'name': name,
            'kind': 'inductive',
            'module': 'Init.Prelude',
            'levelParams': <String>[],
            'type': type(1),
          },
      ],
    });
    final r = LeanToIr(export, module: 'Imported').convert();
    expect(r.problems, isEmpty);
    // Printed as an ascription (since 0.108.0; before, no ProofLang
    // spelling), which re-elaborates to the same coercion.
    final printed = importAndCheck(r);
    expect(printed.mismatches, isEmpty);
    expect(printed.source, contains('|(n: ℝ)| = (n: ℝ)'));
    // A numeral inside keeps its type: `((3: ℕ): ℝ)`, not `(3: ℝ)`, the
    // numeral at ℝ.
    final three = app(
      {
        'k': 'const',
        'n': 'Nat.cast',
        'ls': [
          {'k': 'zero'},
        ],
      },
      [
        c('Real'),
        c('Real.instNatCast'),
        {'k': 'nat', 'v': '3'},
      ],
    );
    final numeral = LeanExport.fromJson({
      'version': 1,
      'module': 'X',
      'declarations': [
        {
          'name': 'X.cast_three',
          'kind': 'theorem',
          'levelParams': <String>[],
          'type': app(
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
            [c('Real'), three, three],
          ),
        },
      ],
      'constants': [
        for (final name in ['Nat', 'Real'])
          {
            'name': name,
            'kind': 'inductive',
            'module': 'Init.Prelude',
            'levelParams': <String>[],
            'type': type(1),
          },
      ],
    });
    final numeralOutcome = importAndCheck(
      LeanToIr(numeral, module: 'Imported').convert(),
    );
    expect(numeralOutcome.mismatches, isEmpty);
    expect(numeralOutcome.source, contains('((3: ℕ): ℝ) = ((3: ℕ): ℝ)'));
    // So does a compound operand: `↑(n - 1)` as `((n - 1: ℕ): ℝ)`. As `(n -
    // 1: ℝ)` it would read back as `↑n - ↑1`, another value at ℕ's
    // truncated subtraction.
    final one = app(c('OfNat.ofNat'), [
      c('Nat'),
      {'k': 'nat', 'v': '1'},
      app(c('instOfNatNat'), [
        {'k': 'nat', 'v': '1'},
      ]),
    ]);
    final difference = app(c('HSub.hSub'), [
      c('Nat'),
      c('Nat'),
      c('Nat'),
      app(c('instHSub'), [c('Nat'), c('instSubNat')]),
      n,
      one,
    ]);
    final castDifference = app(
      {
        'k': 'const',
        'n': 'Nat.cast',
        'ls': [
          {'k': 'zero'},
        ],
      },
      [c('Real'), c('Real.instNatCast'), difference],
    );
    final compound = LeanExport.fromJson({
      'version': 1,
      'module': 'X',
      'declarations': [
        {
          'name': 'X.cast_pred',
          'kind': 'theorem',
          'levelParams': <String>[],
          'type': {
            'k': 'pi',
            'n': 'n',
            'bi': 'default',
            't': c('Nat'),
            'b': app(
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
              [c('Real'), castDifference, castDifference],
            ),
          },
        },
      ],
      'constants': [
        for (final name in ['Nat', 'Real'])
          {
            'name': name,
            'kind': 'inductive',
            'module': 'Init.Prelude',
            'levelParams': <String>[],
            'type': type(1),
          },
      ],
    });
    final compoundImport = LeanToIr(compound, module: 'Imported').convert();
    expect(compoundImport.problems, isEmpty);
    final compoundOutcome = importAndCheck(compoundImport);
    expect(compoundOutcome.mismatches, isEmpty);
    expect(compoundOutcome.source, contains('((n - 1: ℕ): ℝ)'));
    // Partially applied (`Foo.P (@Nat.cast ℝ inst)`), the cast is a
    // constant like any other, not a malformed coercion: no problem.
    final partial = LeanExport.fromJson({
      'version': 1,
      'module': 'X',
      'declarations': [
        {
          'name': 'X.partial',
          'kind': 'theorem',
          'levelParams': <String>[],
          'type': app(c('Foo.P'), [
            app(
              {
                'k': 'const',
                'n': 'Nat.cast',
                'ls': [
                  {'k': 'zero'},
                ],
              },
              [c('Real'), c('Real.instNatCast')],
            ),
          ]),
        },
      ],
      'constants': [
        for (final name in ['Nat', 'Real'])
          {
            'name': name,
            'kind': 'inductive',
            'module': 'Init.Prelude',
            'levelParams': <String>[],
            'type': type(1),
          },
        {
          'name': 'Foo.P',
          'kind': 'definition',
          'module': 'Foo.Defs',
          'levelParams': <String>[],
          'type': {
            'k': 'pi',
            'n': 'f',
            'bi': 'default',
            't': {
              'k': 'pi',
              'n': 'n',
              'bi': 'default',
              't': c('Nat'),
              'b': c('Real'),
            },
            'b': type(0),
          },
        },
      ],
    });
    final p = LeanToIr(partial, module: 'Imported').convert();
    expect(p.problems.where((s) => '$s'.contains('Nat.cast applied')), isEmpty);
    final c2 = compileOne('theorem abs_cast(n ∈ ℕ): |(n: ℝ)| = (n: ℝ)\n');
    expectClean(c2);
    final m = moduleNamed(c2, 'M');
    final mine =
        m.hashes[m.decls.firstWhere((d) => d.ref.name == 'abs_cast').ref];
    expect(r.hashes[r.theorems.single.ref], mine);
  });

  test('unsupported forms are reported, not approximated', () {
    final weird = LeanExport.fromJson({
      'version': 1,
      'module': 'X',
      'declarations': [
        // `∀ (α : Sort (imax u v)), α = α`: ProofLang cannot spell `imax`
        // over parameters (`max` would be a different universe).
        {
          'name': 'X.poly',
          'kind': 'theorem',
          'levelParams': ['u', 'v'],
          'type': {
            'k': 'pi',
            'n': 'α',
            'bi': 'default',
            't': {
              'k': 'sort',
              'l': {
                'k': 'imax',
                'a': {'k': 'param', 'n': 'u'},
                'b': {'k': 'param', 'n': 'v'},
              },
            },
            'b': {
              'k': 'app',
              'f': {
                'k': 'app',
                'f': {
                  'k': 'app',
                  'f': {'k': 'const', 'n': 'Eq', 'ls': <Object>[]},
                  'a': {
                    'k': 'sort',
                    'l': {
                      'k': 'imax',
                      'a': {'k': 'param', 'n': 'u'},
                      'b': {'k': 'param', 'n': 'v'},
                    },
                  },
                },
                'a': {'k': 'bvar', 'i': 0},
              },
              'a': {'k': 'bvar', 'i': 0},
            },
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
    expect(r.problems.map((p) => p.message), ['imax universe levels']);
    // A definition exported without its body is still importable, as an
    // extern (its type is known; its body is not).
    expect(r.externs.single.leanName, 'X.def');
  });

  test('a newer exporter format is refused', () {
    expect(() => LeanExport.fromJson({'version': 99}), throwsFormatException);
  });

  group('since 0.52.0', () {
    // Hand-written exports, in the exporter's format.
    Map<String, Object?> c(String n, [List<Object> ls = const []]) => {
      'k': 'const',
      'n': n,
      'ls': ls,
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
    const prop = {
      'k': 'sort',
      'l': {'k': 'zero'},
    };
    const type = {
      'k': 'sort',
      'l': {
        'k': 'succ',
        'l': {'k': 'zero'},
      },
    };
    const one = {
      'k': 'succ',
      'l': {'k': 'zero'},
    };
    LeanExport export(
      Object theoremType, [
      List<Object> constants = const [],
    ]) => LeanExport.fromJson({
      'version': 1,
      'module': 'X.Thms',
      'declarations': [
        {
          'name': 'X.t',
          'kind': 'theorem',
          'levelParams': <String>[],
          'type': theoremType,
        },
      ],
      'constants': constants,
    });

    test('a partially applied relation is η-expanded, and checks', () {
      // ∀ (α : Type) (P : (α → α → Prop) → Prop), P (@Eq α) → P (@Eq α)
      final eqAlpha = app(c('Eq', [one]), [bvar(1)]);
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'P',
              pi('r', pi('a', bvar(0), pi('b', bvar(1), prop)), prop),
              pi(
                'h',
                app(bvar(0), [eqAlpha]),
                app(bvar(1), [
                  app(c('Eq', [one]), [bvar(2)]),
                ]),
              ),
            ),
          ),
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      expect(r.theorems, hasLength(1));
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('P((λ x: α ↦ λ y: α ↦ x = y))'));
    });

    test('η-expansion names its binders apart (0.57.0)', () {
      // ∀ (α : Type) (x : α) (P : (α → α → Prop) → Prop), P (@Eq α) → x = x:
      // the λ's first binder is not `x`, the theorem's own.
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'x',
              bvar(0),
              pi(
                'P',
                pi('r', pi('a', bvar(1), pi('b', bvar(2), prop)), prop),
                pi(
                  'h',
                  app(bvar(0), [
                    app(c('Eq', [one]), [bvar(2)]),
                  ]),
                  app(c('Eq', [one]), [bvar(3), bvar(2), bvar(2)]),
                ),
              ),
            ),
          ),
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, isNot(contains('λ x: α')));
    });

    test('an operator two instances may provide states its instance '
        '(0.75.0; refused since 0.57.0)', () {
      // ∀ (α : Type) [x y : Preorder α] (a b : α),
      //   @LE.le α (@Preorder.toLE α x) a b: `a ≤ b` would mean whichever
      // instance search picks, so the instance is stated, and so is `x`
      // in it (`Preorder.toLE`'s own instance, which `y` may provide too).
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'x',
              app(c('Preorder', [one]), [bvar(0)]),
              pi(
                'y',
                app(c('Preorder', [one]), [bvar(1)]),
                pi(
                  'a',
                  bvar(2),
                  pi(
                    'b',
                    bvar(3),
                    app(c('LE.le', [one]), [
                      bvar(4),
                      app(c('Preorder.toLE'), [bvar(4), bvar(3)]),
                      bvar(1),
                      bvar(0),
                    ]),
                  ),
                ),
                'instImplicit',
              ),
              'instImplicit',
            ),
          ),
          [
            // Preorder.toLE : {α : Type} → [self : Preorder α] → LE α
            {
              'name': 'Preorder.toLE',
              'kind': 'definition',
              'module': 'Mathlib.Order.Defs.PartialOrder',
              'levelParams': <String>[],
              'type': pi(
                'α',
                type,
                pi(
                  'self',
                  app(c('Preorder', [one]), [bvar(0)]),
                  app(c('LE', [one]), [bvar(1)]),
                  'instImplicit',
                ),
                'implicit',
              ),
            },
          ],
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('le{PreorderToLE{x}}(a, b)'));
    });

    group('an order relation at an instance search builds again from the '
        'sole local instance is the relation (0.116.0)', () {
      // ∀ (α : Type) [x : Preorder α] [y : C α]? (n : ℕ)
      //   (a b : Foo.Sub α n),
      //   @LE.le (Foo.Sub α n) (@Foo.instLE α (@Preorder.toLE α x) n) a b
      // `Foo.instLE`, an instance on `Foo.Sub` as `Subtype.instLE` is on
      // `Set.Elem s` (`Set.orderIsoOfEq_apply`'s), built from `x`, which
      // the carrier does not mention, and from a value, `n` (as `s`): built
      // from the arguments before 0.116.0, so stated. [competitor] is `C`,
      // a second instance at `α`. With [predicate] (0.117.0), `n` is a
      // predicate `P : α → Prop` instead, a type family, so the instance is
      // not built from the arguments either way. With [usedClass], `x` is
      // of that class (`[x : LinearOrder α]`, its `LinearOrder.toLE`). With
      // [competitorFamily], `y` is a family, `[y : ∀ m : ℕ, C α]`. With
      // [both], the instance uses `y` too: `Foo.instLE2 (toLE x) (toLE y)`.
      ImportedModule imported({
        String? competitor,
        bool predicate = false,
        String usedClass = 'Preorder',
        bool competitorFamily = false,
        bool both = false,
      }) {
        // Each binder after `x` sits one deeper with `y` in scope.
        final k = competitor != null ? 1 : 0;
        // `n`'s type at [depth] binders below `α`.
        Object nType(int depth) =>
            predicate ? pi('v', bvar(depth), prop) : c('Nat');
        final preorder = c('Preorder', [one]);
        final used = c(usedClass, [one]);
        Object afterX(Object body) => competitor != null
            ? pi(
                'y',
                competitorFamily
                    ? pi('m', c('Nat'), app(c(competitor, [one]), [bvar(2)]))
                    : app(c(competitor, [one]), [bvar(1)]),
                body,
                'instImplicit',
              )
            : body;
        // The instance at `Foo.Sub α n`, under `α x y? n a b`.
        final instance = both
            ? app(c('Foo.instLE2'), [
                bvar(4 + k),
                app(c('$usedClass.toLE'), [bvar(4 + k), bvar(3 + k)]),
                app(c('Preorder.toLE'), [bvar(4 + k), bvar(3)]),
                bvar(2),
              ])
            : app(c('Foo.instLE'), [
                bvar(4 + k),
                app(c('$usedClass.toLE'), [bvar(4 + k), bvar(3 + k)]),
                bvar(2),
              ]);
        // `{α : Type} → [self : C α] → LE α`, a class's projection to `LE`.
        Object toLE(Object cls) => pi(
          'α',
          type,
          pi(
            'self',
            app(cls, [bvar(0)]),
            app(c('LE', [one]), [bvar(1)]),
            'instImplicit',
          ),
          'implicit',
        );
        return LeanToIr(
          export(
            pi(
              'α',
              type,
              pi(
                'x',
                app(used, [bvar(0)]),
                afterX(
                  pi(
                    'n',
                    nType(1 + k),
                    pi(
                      'a',
                      app(c('Foo.Sub'), [bvar(2 + k), bvar(0)]),
                      pi(
                        'b',
                        app(c('Foo.Sub'), [bvar(3 + k), bvar(1)]),
                        app(c('LE.le', [one]), [
                          app(c('Foo.Sub'), [bvar(4 + k), bvar(2)]),
                          instance,
                          bvar(1),
                          bvar(0),
                        ]),
                      ),
                    ),
                  ),
                ),
                'instImplicit',
              ),
            ),
            [
              // Preorder.toLE : {α : Type} → [self : Preorder α] → LE α
              {
                'name': 'Preorder.toLE',
                'kind': 'definition',
                'module': 'Mathlib.Order.Defs.PartialOrder',
                'levelParams': <String>[],
                'type': toLE(preorder),
              },
              // [usedClass]'s own, as `LinearOrder.toLE`.
              if (usedClass != 'Preorder')
                {
                  'name': '$usedClass.toLE',
                  'kind': 'definition',
                  'module': 'Mathlib.Order.Defs.LinearOrder',
                  'levelParams': <String>[],
                  'type': toLE(used),
                },
              // Foo.instLE2 : {α : Type} → [LE α] → [LE α] → {n : ℕ} →
              //   LE (Foo.Sub α n), built from two instances at `α`.
              if (both)
                {
                  'name': 'Foo.instLE2',
                  'kind': 'definition',
                  'module': 'Foo.Defs',
                  'levelParams': <String>[],
                  'instanceReducible': true,
                  'type': pi(
                    'α',
                    type,
                    pi(
                      'i',
                      app(c('LE', [one]), [bvar(0)]),
                      pi(
                        'j',
                        app(c('LE', [one]), [bvar(1)]),
                        pi(
                          'n',
                          nType(2),
                          app(c('LE', [one]), [
                            app(c('Foo.Sub'), [bvar(3), bvar(0)]),
                          ]),
                          'implicit',
                        ),
                        'instImplicit',
                      ),
                      'instImplicit',
                    ),
                    'implicit',
                  ),
                },
              // Foo.Sub : (α : Type) → ℕ → Type
              {
                'name': 'Foo.Sub',
                'kind': 'axiom',
                'module': 'Foo.Defs',
                'levelParams': <String>[],
                'type': pi('α', type, pi('n', nType(0), type)),
              },
              // Foo.instLE : {α : Type} → [LE α] → {n : ℕ} →
              //   LE (Foo.Sub α n), instance-reducible as instances are.
              {
                'name': 'Foo.instLE',
                'kind': 'definition',
                'module': 'Foo.Defs',
                'levelParams': <String>[],
                'instanceReducible': true,
                'type': pi(
                  'α',
                  type,
                  pi(
                    'inst',
                    app(c('LE', [one]), [bvar(0)]),
                    pi(
                      'n',
                      nType(1),
                      app(c('LE', [one]), [
                        app(c('Foo.Sub'), [bvar(2), bvar(0)]),
                      ]),
                      'implicit',
                    ),
                    'instImplicit',
                  ),
                  'implicit',
                ),
              },
              // Foo.Ord : Type → Type, a class no extern names as one.
              {
                'name': 'Foo.Ord',
                'kind': 'inductive',
                'module': 'Foo.Defs',
                'levelParams': <String>[],
                'type': pi('α', type, type),
              },
              // Unique : Type → Type, Mathlib's, whose instances are data
              // (a default element) yet provide no order.
              {
                'name': 'Unique',
                'kind': 'inductive',
                'module': 'Mathlib.Logic.Unique',
                'levelParams': <String>[],
                'type': pi('α', type, type),
              },
            ],
          ),
          module: 'X',
        ).convert();
      }

      test('alone: `a ≤ b`, and checks', () {
        final r = imported();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('a ≤ b'));
        expect(outcome.source, isNot(contains('le{')));
      });

      test('beside another `Preorder α`: search may take either, so the '
          'instance is stated, as before', () {
        final r = imported(competitor: 'Preorder');
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('le{(FooInstLE{PreorderToLE{x}}'));
      });

      test('beside an instance binder of a class not known as one: it '
          'may provide `≤` too, so the instance is stated', () {
        final r = imported(competitor: 'Foo.Ord');
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('le{(FooInstLE{PreorderToLE{x}}'));
      });

      test('at a predicate alone: `a ≤ b` (0.117.0)', () {
        final r = imported(predicate: true);
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('a ≤ b'));
        expect(outcome.source, isNot(contains('le{')));
      });

      test('at a predicate beside another `Preorder α`: the competitor is '
          'at `α`, not the carrier, and still counts, so the instance is '
          'stated (0.117.0; read `a ≤ b` before)', () {
        final r = imported(competitor: 'Preorder', predicate: true);
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('le{(FooInstLE{PreorderToLE{x}}'));
      });

      test('at a predicate beside a `Unique α`: it provides no order, so '
          '`a ≤ b` (0.117.0, as `OrderIso.prodUnique_apply`)', () {
        final r = imported(competitor: 'Unique', predicate: true);
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('a ≤ b'));
        expect(outcome.source, isNot(contains('le{')));
      });

      test('at a predicate beside an instance binder of a class not known '
          'as one: it may provide `LE α`, so the instance is stated '
          '(0.117.0)', () {
        final r = imported(competitor: 'Foo.Ord', predicate: true);
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('le{(FooInstLE{PreorderToLE{x}}'));
      });

      test('at a predicate, a `DecidableEq α` competes with a used '
          '`LinearOrder α`, which provides it, not with a `Preorder α` '
          '(review of 0.117.0)', () {
        final linear = imported(
          competitor: 'DecidableEq',
          predicate: true,
          usedClass: 'LinearOrder',
        );
        expect(linear.problems, isEmpty);
        final stated = importAndCheck(linear);
        expect(stated.mismatches, isEmpty, reason: stated.source);
        // Stated; its own `LE α` left to search, which `DecidableEq` does
        // not provide ([_externInstanceMissed]'s families).
        expect(stated.source, contains('le{(FooInstLE'));

        final preorder = imported(competitor: 'DecidableEq', predicate: true);
        expect(preorder.problems, isEmpty);
        final plain = importAndCheck(preorder);
        expect(plain.mismatches, isEmpty, reason: plain.source);
        expect(plain.source, contains('a ≤ b'));
        expect(plain.source, isNot(contains('le{')));
      });

      test('at a predicate beside a `Fintype α`: it does not provide a used '
          '`DecidableEq α`, as a `LinearOrder α` may (0.136.0, the matrix '
          '`1`)', () {
        String sourceBeside(String competitor) {
          final r = imported(
            competitor: competitor,
            predicate: true,
            usedClass: 'DecidableEq',
          );
          expect(r.problems, isEmpty);
          final outcome = importAndCheck(r);
          expect(outcome.mismatches, isEmpty, reason: outcome.source);
          return outcome.source;
        }

        expect(sourceBeside('Fintype'), isNot(contains('le{')));
        expect(sourceBeside('LinearOrder'), contains('le{(FooInstLE'));
        expect(sourceBeside('Foo.Ord'), contains('le{(FooInstLE'));
      });

      test('at a predicate beside an instance family `∀ m, Preorder α`: '
          'its members are at `α` too, so the instance is stated (review '
          'of 0.117.0)', () {
        final r = imported(
          competitor: 'Preorder',
          predicate: true,
          competitorFamily: true,
        );
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        // Stated (plain `a ≤ b` before); its own `LE α` left to search,
        // where the family is not compared, as for any extern's instance.
        expect(outcome.source, contains('le{(FooInstLE'));
        expect(outcome.source, isNot(contains('a ≤ b')));
      });

      test('at a predicate, built from two used `Preorder α`s: one search '
          'at `LE α` cannot build both, so the instance is stated (review '
          'of 0.117.0)', () {
        final r = imported(competitor: 'Preorder', predicate: true, both: true);
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('le{(FooInstLE2{'));
      });
    });

    test('`≥` at a local instance not built from the arguments is read as '
        'before 0.116.0, beside an instance family (review of 0.116.0)', () {
      // ∀ (α : Type) [x : Preorder α] [fam : ∀ n : ℕ, Preorder α]
      //   (a b : α), @GE.ge α (@Preorder.toLE α x) a b. `Preorder.toLE x`
      // is no instance built from the arguments, so the instance-family
      // check of 0.105.0's `fromCarrier` must not refuse it.
      final preorder = c('Preorder', [one]);
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'x',
              app(preorder, [bvar(0)]),
              pi(
                'fam',
                pi('n', c('Nat'), app(preorder, [bvar(2)])),
                pi(
                  'a',
                  bvar(2),
                  pi(
                    'b',
                    bvar(3),
                    app(c('GE.ge', [one]), [
                      bvar(4),
                      app(c('Preorder.toLE'), [bvar(4), bvar(3)]),
                      bvar(1),
                      bvar(0),
                    ]),
                  ),
                ),
                'instImplicit',
              ),
              'instImplicit',
            ),
          ),
          [
            {
              'name': 'Preorder.toLE',
              'kind': 'definition',
              'module': 'Mathlib.Order.Defs.PartialOrder',
              'levelParams': <String>[],
              'instanceReducible': true,
              'type': pi(
                'α',
                type,
                pi(
                  'self',
                  app(preorder, [bvar(0)]),
                  app(c('LE', [one]), [bvar(1)]),
                  'instImplicit',
                ),
                'implicit',
              ),
            },
          ],
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      expect(importAndCheck(r).source, contains('a ≥ b'));
    });

    test('a bare `Not` is `λ p: Prop ↦ ¬p`, and checks (0.76.0)', () {
      // ∀ (P : (Prop → Prop) → Prop), P Not → P Not
      final pNot = app(bvar(0), [c('Not')]);
      final r = LeanToIr(
        export(
          pi(
            'P',
            pi('f', pi('a', prop, prop), prop),
            pi('h', pNot, app(bvar(1), [c('Not')])),
          ),
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('P((λ p: Prop ↦ ¬p))'));
    });

    test('an operator applied past its operands applies its result '
        '(0.76.0)', () {
      // ∀ (f g : Nat → Nat) (n : Nat), @Function.comp Nat Nat Nat f g n = f
      // (g n): `(f ∘ g)(n)`.
      final comp = app(c('Function.comp', [one, one, one]), [
        c('Nat'),
        c('Nat'),
        c('Nat'),
        bvar(2),
        bvar(1),
        bvar(0),
      ]);
      final r = LeanToIr(
        export(
          pi(
            'f',
            pi('a', c('Nat'), c('Nat')),
            pi(
              'g',
              pi('a', c('Nat'), c('Nat')),
              pi(
                'n',
                c('Nat'),
                app(c('Eq', [one]), [
                  c('Nat'),
                  comp,
                  app(bvar(2), [
                    app(bvar(1), [bvar(0)]),
                  ]),
                ]),
              ),
            ),
          ),
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('(f ∘ g)(n) = f(g(n))'));
    });

    test('a pointwise \\ applied past its operands applies its result '
        '(0.83.0)', () {
      // ∀ (β : Type) [inst : SDiff β] (x y : Nat → β) (i : Nat),
      // (x \ y) i = x i \ y i (`Pi.sdiff_apply`): `(x \ y)(i)`, at Lean's
      // pointwise instance, which the checker finds from `inst`.
      const zero = {'k': 'zero'};
      // Under `β` and `inst`, then the arrow's own `a`.
      final natToBeta = pi('a', c('Nat'), bvar(2));
      final r = LeanToIr(
        export(
          pi(
            'β',
            type,
            pi(
              'inst',
              app(c('SDiff', [zero]), [bvar(0)]),
              pi(
                'x',
                natToBeta,
                pi(
                  'y',
                  pi('a', c('Nat'), bvar(3)),
                  pi(
                    'i',
                    c('Nat'),
                    app(c('Eq', [one]), [
                      bvar(4),
                      app(c('SDiff.sdiff', [zero]), [
                        pi('a', c('Nat'), bvar(5)),
                        c('X.piInst'),
                        bvar(2),
                        bvar(1),
                        bvar(0),
                      ]),
                      app(c('SDiff.sdiff', [zero]), [
                        bvar(4),
                        bvar(3),
                        app(bvar(2), [bvar(0)]),
                        app(bvar(1), [bvar(0)]),
                      ]),
                    ]),
                  ),
                ),
              ),
              'instImplicit',
            ),
          ),
          [
            {
              'name': 'SDiff',
              'kind': 'inductive',
              'module': 'Init.Core',
              'levelParams': <String>[],
              'type': pi('α', type, type),
            },
          ],
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('(x \\ y)(i) = x(i) \\ y(i)'));
    });

    test('\\ at a carrier that is no set nor function, by an instance no '
        'local `SDiff` binder is, stays the extern `SDiff.sdiff` '
        '(0.119.0)', () {
      // ∀ (β : Type) [inst : Foo.CoHeyting β] (a b : β),
      //   @SDiff.sdiff β (Foo.CoHeyting.toSDiff inst) a b = …
      // (`isLeast_sdiff`'s co-Heyting `a \ b`): ProofLang's `\` there is
      // a set's, so the checker refused it read as `\`.
      const zero = {'k': 'zero'};
      Object sdiff(Object a, Object b) => app(c('SDiff.sdiff', [zero]), [
        bvar(3),
        app(c('Foo.CoHeyting.toSDiff'), [bvar(3), bvar(2)]),
        a,
        b,
      ]);
      final r = LeanToIr(
        export(
          pi(
            'β',
            type,
            pi(
              'inst',
              app(c('Foo.CoHeyting', [zero]), [bvar(0)]),
              pi(
                'a',
                bvar(1),
                pi(
                  'b',
                  bvar(2),
                  app(c('Eq', [one]), [
                    bvar(3),
                    sdiff(bvar(1), bvar(0)),
                    sdiff(bvar(1), bvar(0)),
                  ]),
                ),
              ),
              'instImplicit',
            ),
          ),
          [
            {
              'name': 'SDiff',
              'kind': 'inductive',
              'module': 'Init.Core',
              'levelParams': <String>[],
              'type': pi('α', type, type),
            },
            // Foo.CoHeyting : Type → Type, a class providing `SDiff`.
            {
              'name': 'Foo.CoHeyting',
              'kind': 'inductive',
              'module': 'Foo.Defs',
              'levelParams': <String>[],
              'type': pi('α', type, type),
            },
            // Foo.CoHeyting.toSDiff : {α : Type} → [self : Foo.CoHeyting
            //   α] → SDiff α
            {
              'name': 'Foo.CoHeyting.toSDiff',
              'kind': 'definition',
              'module': 'Foo.Defs',
              'levelParams': <String>[],
              'type': pi(
                'α',
                type,
                pi(
                  'self',
                  app(c('Foo.CoHeyting', [zero]), [bvar(0)]),
                  app(c('SDiff', [zero]), [bvar(1)]),
                  'instImplicit',
                ),
                'implicit',
              ),
            },
            // SDiff.sdiff : {α : Type} → [self : SDiff α] → α → α → α
            {
              'name': 'SDiff.sdiff',
              'kind': 'definition',
              'module': 'Init.Core',
              'levelParams': <String>[],
              'type': pi(
                'α',
                type,
                pi(
                  'self',
                  app(c('SDiff', [zero]), [bvar(0)]),
                  pi('a', bvar(1), pi('b', bvar(2), bvar(3))),
                  'instImplicit',
                ),
                'implicit',
              ),
            },
          ],
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('SDiffSdiff(a, b) = SDiffSdiff(a, b)'));
      expect(outcome.source, isNot(contains('a \\ b')));
    });

    /// `∀ (β : Type) [x : rival β] [inst : SDiff β] (a b : β),
    /// @SDiff.sdiff β inst a b = @SDiff.sdiff β inst a b`, converted: a
    /// `\` at a local instance beside a binder of the class [rival].
    ImportedModule sdiffBeside(String rival, {bool stateInstances = true}) {
      const zero = {'k': 'zero'};
      Object sdiff() =>
          app(c('SDiff.sdiff', [zero]), [bvar(4), bvar(2), bvar(1), bvar(0)]);
      return LeanToIr(
        export(
          pi(
            'β',
            type,
            pi(
              'x',
              app(c(rival, [zero]), [bvar(0)]),
              pi(
                'inst',
                app(c('SDiff', [zero]), [bvar(1)]),
                pi(
                  'a',
                  bvar(2),
                  pi(
                    'b',
                    bvar(3),
                    app(c('Eq', [one]), [bvar(4), sdiff(), sdiff()]),
                  ),
                ),
                'instImplicit',
              ),
              'instImplicit',
            ),
          ),
          [
            // SDiff, and Foo.Rival: Type → Type, classes outside the prelude.
            for (final (name, module) in [
              ('SDiff', 'Init.Core'),
              ('Foo.Rival', 'Foo.Defs'),
            ])
              {
                'name': name,
                'kind': 'inductive',
                'module': module,
                'levelParams': <String>[],
                'type': pi('α', type, type),
              },
            // SDiff.sdiff : {α : Type} → [self : SDiff α] → α → α → α
            {
              'name': 'SDiff.sdiff',
              'kind': 'definition',
              'module': 'Init.Core',
              'levelParams': <String>[],
              'type': pi(
                'α',
                type,
                pi(
                  'self',
                  app(c('SDiff', [zero]), [bvar(0)]),
                  pi('a', bvar(1), pi('b', bvar(2), bvar(3))),
                  'instImplicit',
                ),
                'implicit',
              ),
            },
          ],
        ),
        module: 'X',
        stateLocalInstances: stateInstances,
      ).convert();
    }

    test('\\ at a local `SDiff` beside a prelude class, which provides none, '
        'is `\\` (0.126.0)', () {
      // `symmDiff_def`'s `[Max α] [SDiff α]`: refused before.
      final r = sdiffBeside('Max');
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('a \\ b = a \\ b'));
    });

    test('\\ at a local `SDiff` beside a class that may provide it too states '
        'its instance (0.126.0)', () {
      // `Function.Injective.generalizedCoheytingAlgebra`'s `[Bot α] [SDiff
      // α]`: refused before.
      final r = sdiffBeside('Foo.Rival');
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(
        outcome.source,
        contains('SDiffSdiff{inst}(a, b) = SDiffSdiff{inst}(a, b)'),
      );
      // Offline verification's conversion refuses it, as before: the source
      // may say `a \ b`, and the two would hash apart.
      final offline = sdiffBeside('Foo.Rival', stateInstances: false);
      expect(offline.theorems, isEmpty);
      expect(
        offline.problems.single.message,
        contains('two instances may provide it'),
      );
    });

    test('\\ at a local `SDiff` in a definition states its instance '
        '(0.126.0)', () {
      // def X.d {β : Type} [inst : SDiff β] (a b : β) : β := a \ b
      // (`symmDiff`'s): as `a \ b`, which drops `inst`, the definition at
      // two instances would unfold to one term.
      const zero = {'k': 'zero'};
      Object lam(String n, Object t, Object b, [String bi = 'default']) => {
        'k': 'lam',
        'n': n,
        'bi': bi,
        't': t,
        'b': b,
      };
      final sdiffOf = app(c('SDiff', [zero]), [bvar(0)]);
      final r = LeanToIr(
        LeanExport.fromJson({
          'version': 1,
          'module': 'X.Defs',
          'declarations': [
            {
              'name': 'X.d',
              'kind': 'definition',
              'levelParams': <String>[],
              'type': pi(
                'β',
                type,
                pi(
                  'inst',
                  sdiffOf,
                  pi('a', bvar(1), pi('b', bvar(2), bvar(3))),
                  'instImplicit',
                ),
                'implicit',
              ),
              'value': lam(
                'β',
                type,
                lam(
                  'inst',
                  sdiffOf,
                  lam(
                    'a',
                    bvar(1),
                    lam(
                      'b',
                      bvar(2),
                      app(c('SDiff.sdiff', [zero]), [
                        bvar(3),
                        bvar(2),
                        bvar(1),
                        bvar(0),
                      ]),
                    ),
                  ),
                  'instImplicit',
                ),
                'implicit',
              ),
            },
          ],
          'constants': [
            {
              'name': 'SDiff',
              'kind': 'inductive',
              'module': 'Init.Core',
              'levelParams': <String>[],
              'type': pi('α', type, type),
            },
            {
              'name': 'SDiff.sdiff',
              'kind': 'definition',
              'module': 'Init.Core',
              'levelParams': <String>[],
              'type': pi(
                'α',
                type,
                pi(
                  'self',
                  sdiffOf,
                  pi('a', bvar(1), pi('b', bvar(2), bvar(3))),
                  'instImplicit',
                ),
                'implicit',
              ),
            },
          ],
        }),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('SDiffSdiff{inst}(a, b)'));
    });

    test('≤, ≥, < and > at a local order in a definition state it '
        '(0.129.0)', () {
      // def X.d {β : Type} [x : [cls] β] (a b : β) : Prop := [relation] a b,
      // [relation]'s instance `x`, or `x`'s [through] (`Preorder.toLE x`).
      // As `a ≤ b`, which drops `x`, the definition at two orders unfolded
      // to one term (`IsTop`, `Monotone`).
      const zero = {'k': 'zero'};
      Object lam(String n, Object t, Object b, [String bi = 'default']) => {
        'k': 'lam',
        'n': n,
        'bi': bi,
        't': t,
        'b': b,
      };
      ImportedModule defined(
        String relation,
        String cls, {
        String? through,
        bool stateInstances = true,
      }) {
        final order = app(c(cls, [zero]), [bvar(0)]);
        final x = through == null
            ? bvar(2)
            : app(c(through, [zero]), [bvar(3), bvar(2)]);
        return LeanToIr(
          LeanExport.fromJson({
            'version': 1,
            'module': 'X.Defs',
            'declarations': [
              {
                'name': 'X.d',
                'kind': 'definition',
                'levelParams': <String>[],
                'type': pi(
                  'β',
                  type,
                  pi(
                    'x',
                    order,
                    pi('a', bvar(1), pi('b', bvar(2), prop)),
                    'instImplicit',
                  ),
                  'implicit',
                ),
                'value': lam(
                  'β',
                  type,
                  lam(
                    'x',
                    order,
                    lam(
                      'a',
                      bvar(1),
                      lam(
                        'b',
                        bvar(2),
                        app(c(relation, [zero]), [
                          bvar(3),
                          x,
                          bvar(1),
                          bvar(0),
                        ]),
                      ),
                    ),
                    'instImplicit',
                  ),
                  'implicit',
                ),
              },
            ],
            'constants': [
              if (through != null)
                {
                  'name': through,
                  'kind': 'definition',
                  'module': 'Foo.Order',
                  'levelParams': <String>[],
                  'type': pi(
                    'α',
                    type,
                    pi(
                      'self',
                      order,
                      app(c('LE', [zero]), [bvar(1)]),
                      'instImplicit',
                    ),
                    'implicit',
                  ),
                },
            ],
          }),
          module: 'X',
          stateLocalInstances: stateInstances,
        ).convert();
      }

      String source(ImportedModule r) {
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        return outcome.source;
      }

      expect(source(defined('LE.le', 'LE')), contains(': le{x}(a, b)'));
      expect(source(defined('LT.lt', 'LT')), contains(': lt{x}(a, b)'));
      // `≥` and `>` have no form at an instance: what Lean unfolds them to.
      expect(source(defined('GE.ge', 'LE')), contains(': le{x}(b, a)'));
      expect(source(defined('GT.gt', 'LT')), contains(': lt{x}(b, a)'));
      // The projection's own instance too: a definition whose value leaves
      // one to search does not unfold.
      expect(
        source(defined('LE.le', 'Preorder', through: 'Preorder.toLE')),
        contains(': le{PreorderToLE{x}}(a, b)'),
      );
      // Not for offline verification, whose ProofLang source may say `a ≤ b`.
      expect(
        source(defined('LE.le', 'LE', stateInstances: false)),
        contains(': a ≤ b'),
      );
    });

    test('≥ given as a relation in a definition states its order too '
        '(0.129.0)', () {
      // def X.d {β : Type} [x : LE β] (a : β) : Prop :=
      //   Foo.rel β (@GE.ge β x), Foo.rel : (α : Type) → (α → α → Prop) →
      // Prop; and Foo.pred β (@GE.ge β x a), of one argument.
      const zero = {'k': 'zero'};
      Object lam(String n, Object t, Object b, [String bi = 'default']) => {
        'k': 'lam',
        'n': n,
        'bi': bi,
        't': t,
        'b': b,
      };
      final order = app(c('LE', [zero]), [bvar(0)]);
      final ge = app(c('GE.ge', [zero]), [bvar(2), bvar(1)]);
      String source(Object body) {
        final r = LeanToIr(
          LeanExport.fromJson({
            'version': 1,
            'module': 'X.Defs',
            'declarations': [
              {
                'name': 'X.d',
                'kind': 'definition',
                'levelParams': <String>[],
                'type': pi(
                  'β',
                  type,
                  pi('x', order, pi('a', bvar(1), prop), 'instImplicit'),
                  'implicit',
                ),
                'value': lam(
                  'β',
                  type,
                  lam('x', order, lam('a', bvar(1), body), 'instImplicit'),
                  'implicit',
                ),
              },
            ],
            'constants': [
              {
                'name': 'Foo.rel',
                'kind': 'definition',
                'module': 'Foo.Defs',
                'levelParams': <String>[],
                'type': pi(
                  'α',
                  type,
                  pi('r', pi('a', bvar(0), pi('b', bvar(1), prop)), prop),
                ),
              },
              {
                'name': 'Foo.pred',
                'kind': 'definition',
                'module': 'Foo.Defs',
                'levelParams': <String>[],
                'type': pi('α', type, pi('p', pi('a', bvar(0), prop), prop)),
              },
            ],
          }),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        return outcome.source;
      }

      expect(
        source(app(c('Foo.rel'), [bvar(2), ge])),
        contains(RegExp(r"λ (\S+): β ↦ λ (\S+): β ↦ le\{x\}\(\2, \1\)")),
      );
      expect(
        source(
          app(c('Foo.pred'), [
            bvar(2),
            app(ge, [bvar(0)]),
          ]),
        ),
        contains(RegExp(r'λ (\S+): β ↦ le\{x\}\(\1, a\)')),
      );
    });

    test('the type of a constant a definition mentions states none '
        '(0.129.0)', () {
      // def X.d {β : Type} [x : LE β] (a : β) : Prop :=
      //   @Foo.q β x a (fun _ : a ≤ a => True), where
      // Foo.q : {α : Type} → [i : LE α] → (a : α) → (a ≤ a → Prop) → Prop.
      // Its type is the constant's own wherever it is first mentioned: read
      // as the definition's body, it would be `le{i}(a, a)` here only.
      const zero = {'k': 'zero'};
      Object lam(String n, Object t, Object b, [String bi = 'default']) => {
        'k': 'lam',
        'n': n,
        'bi': bi,
        't': t,
        'b': b,
      };
      final order = app(c('LE', [zero]), [bvar(0)]);
      // `a ≤ a` under `α`, its order and `a`.
      final le = app(c('LE.le', [zero]), [bvar(2), bvar(1), bvar(0), bvar(0)]);
      final r = LeanToIr(
        LeanExport.fromJson({
          'version': 1,
          'module': 'X.Defs',
          'declarations': [
            {
              'name': 'X.d',
              'kind': 'definition',
              'levelParams': <String>[],
              'type': pi(
                'β',
                type,
                pi('x', order, pi('a', bvar(1), prop), 'instImplicit'),
                'implicit',
              ),
              'value': lam(
                'β',
                type,
                lam(
                  'x',
                  order,
                  lam(
                    'a',
                    bvar(1),
                    app(c('Foo.q', [zero]), [
                      bvar(2),
                      bvar(1),
                      bvar(0),
                      lam('h', le, c('True')),
                    ]),
                  ),
                  'instImplicit',
                ),
                'implicit',
              ),
            },
          ],
          'constants': [
            {
              'name': 'Foo.q',
              'kind': 'definition',
              'module': 'Foo.Order',
              'levelParams': <String>[],
              'type': pi(
                'α',
                type,
                pi(
                  'i',
                  order,
                  pi('a', bvar(1), pi('r', pi('h', le, prop), prop)),
                  'instImplicit',
                ),
                'implicit',
              ),
            },
          ],
        }),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      final lines = outcome.source.split('\n');
      final extern = lines.singleWhere((l) => l.startsWith('extern FooQ'));
      expect(extern, contains('a ≤ a'));
      expect(extern, isNot(contains('le{')));
      final definition = lines.singleWhere((l) => l.startsWith('definition d'));
      expect(definition, contains('le{x}(a, a)'));
    });

    test('≤ at an instance that is not registered states it (0.129.0)', () {
      // ∀ (β : Type) [x : Foo.S β] (a b : β), @LE.le β (@Foo.order β x) a b.
      // Search finds no `IsSimpleOrder.linearOrder`, "not an instance to
      // prevent loops"; `a ≤ b` failed in Lean.
      const zero = {'k': 'zero'};
      String source({required bool unregistered}) {
        final r = LeanToIr(
          export(
            pi(
              'β',
              type,
              pi(
                'x',
                app(c('Foo.S', [zero]), [bvar(0)]),
                pi(
                  'a',
                  bvar(1),
                  pi(
                    'b',
                    bvar(2),
                    app(c('LE.le', [zero]), [
                      bvar(3),
                      app(c('Foo.order', [zero]), [bvar(3), bvar(2)]),
                      bvar(1),
                      bvar(0),
                    ]),
                  ),
                ),
                'instImplicit',
              ),
            ),
            [
              {
                'name': 'Foo.S',
                'kind': 'inductive',
                'module': 'Foo.Defs',
                'levelParams': <String>[],
                'type': pi('α', type, type),
              },
              {
                'name': 'Foo.order',
                'kind': 'definition',
                'module': 'Foo.Defs',
                'levelParams': <String>[],
                'type': pi(
                  'α',
                  type,
                  pi(
                    'x',
                    app(c('Foo.S', [zero]), [bvar(0)]),
                    app(c('LE', [zero]), [bvar(1)]),
                    'instImplicit',
                  ),
                  'implicit',
                ),
                if (unregistered) 'unregisteredInstance': true,
              },
            ],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        return outcome.source;
      }

      expect(source(unregistered: true), contains('le{'));
      expect(source(unregistered: true), contains('FooOrder'));
      expect(source(unregistered: false), contains('a ≤ b'));
    });

    group('≤ at an instance search cannot choose states it (0.134.0)', () {
      // ∀ (β ι : Type) [x : ⟨given⟩] (i : ι) (a b : β), @LE.le β ⟨order⟩ a b.
      const zero = {'k': 'zero'};
      Object leOf(int carrier) => app(c('LE', [zero]), [bvar(carrier)]);
      String source(Object given, Object order) {
        final r = LeanToIr(
          export(
            pi(
              'β',
              type,
              pi(
                'ι',
                type,
                pi(
                  'x',
                  given,
                  pi(
                    'i',
                    bvar(1),
                    pi(
                      'a',
                      bvar(3),
                      pi(
                        'b',
                        bvar(4),
                        app(c('LE.le', [zero]), [
                          bvar(5),
                          order,
                          bvar(1),
                          bvar(0),
                        ]),
                      ),
                    ),
                  ),
                  'instImplicit',
                ),
              ),
            ),
            [
              // Foo.meet : {α : Type} → α → α → α, as `Min.min`: its type
              // names no class, whatever it is at.
              {
                'name': 'Foo.meet',
                'kind': 'definition',
                'module': 'Foo.Defs',
                'levelParams': <String>[],
                'type': pi(
                  'α',
                  type,
                  pi('a', bvar(0), pi('b', bvar(1), bvar(2))),
                  'implicit',
                ),
              },
            ],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        return outcome.source;
      }

      test('a member of a family (`t i` of `t : ι → LE β`)', () {
        // Its class does not mention `i`, so search has none to try.
        final s = source(pi('j', bvar(0), leOf(2)), app(bvar(3), [bvar(2)]));
        expect(s, contains('le{x(i)}(a, b)'));
      });

      test('what an operation on instances gives (`s ⊓ t`)', () {
        final s = source(
          leOf(1),
          app(c('Foo.meet', [zero]), [leOf(5), bvar(3), bvar(3)]),
        );
        expect(s, contains('le{FooMeet(x, x)}(a, b)'));
      });

      test('…and not the instance in scope itself', () {
        expect(source(leOf(1), bvar(3)), contains('a ≤ b'));
      });
    });

    group("a prelude constant's own instance (0.130.0)", () {
      // ∀ (α : Type) [t₁ t₂ : TopologicalSpace α] (a : α),
      //   @nhds α t₁ a = @nhds α t₂ a, or with [second] false `t₁` alone, on
      // both sides. Left to search, both sides read `nhds(a)`.
      ImportedModule convert({required bool second, bool state = true}) {
        final space = app(c('TopologicalSpace', [one]), [bvar(second ? 1 : 0)]);
        Map<String, Object?> nhdsAt(int instance) => app(c('nhds', [one]), [
          bvar(second ? 3 : 2),
          bvar(instance),
          bvar(0),
        ]);
        final equation = pi(
          'a',
          bvar(second ? 2 : 1),
          app(c('Eq', [one]), [
            app(c('Filter', [one]), [bvar(second ? 3 : 2)]),
            nhdsAt(second ? 2 : 1),
            nhdsAt(1),
          ]),
        );
        return LeanToIr(
          export(
            pi(
              'α',
              type,
              second
                  ? pi(
                      't₁',
                      app(c('TopologicalSpace', [one]), [bvar(0)]),
                      pi('t₂', space, equation, 'instImplicit'),
                      'instImplicit',
                    )
                  : pi('t₁', space, equation, 'instImplicit'),
            ),
            [
              {
                'name': 'nhds',
                'kind': 'definition',
                'module': 'Mathlib.Topology.Defs.Filter',
                'levelParams': <String>[],
                'type': pi(
                  'X',
                  type,
                  pi(
                    'inst',
                    app(c('TopologicalSpace', [one]), [bvar(0)]),
                    pi('x', bvar(1), app(c('Filter', [one]), [bvar(2)])),
                    'instImplicit',
                  ),
                  'implicit',
                ),
              },
            ],
          ),
          module: 'X',
          stateLocalInstances: state,
        ).convert();
      }

      test('is stated where search may take another', () {
        final r = convert(second: true);
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('nhds{t₁}(a) = nhds{t₂}(a)'));
      });

      test('is left to search where it is the only one', () {
        final outcome = importAndCheck(convert(second: false));
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('nhds(a) = nhds(a)'));
      });

      test('is left to search for offline verification', () {
        // The source may leave it so; stated, it would be another statement.
        final r = convert(second: true, state: false);
        expect(
          const IrPrinter().term(r.theorems.single.statement),
          isNot(contains('t₁')),
        );
      });
    });

    test('a constant of implicit parameters only, applied past them, is '
        'ascribed its function type before its arguments (0.120.0)', () {
      // ∀ (ι : Type) (β : ι → Type) [x : ∀ j, Bot (β j)] (i : ι),
      //   @Bot.bot (∀ j, β j) Pi.instBot i = @Bot.bot (β i) (x i)
      // (`Pi.bot_apply`): `(BotBot: (j: ι) → β(j))(i)`. As one call,
      // `(BotBot(i): β(i))`, nothing fixed the type `⊥` is at, and it read
      // back as another term.
      final bot = c('Bot', [one]);
      final piType = pi('j', bvar(3), app(bvar(3), [bvar(0)]));
      final r = LeanToIr(
        export(
          pi(
            'ι',
            type,
            pi(
              'β',
              pi('a', bvar(0), type),
              pi(
                'x',
                pi(
                  'j',
                  bvar(1),
                  app(bot, [
                    app(bvar(1), [bvar(0)]),
                  ]),
                ),
                pi(
                  'i',
                  bvar(2),
                  app(c('Eq', [one]), [
                    app(bvar(2), [bvar(0)]),
                    app(c('Bot.bot', [one]), [
                      piType,
                      app(c('Pi.instBot'), [bvar(3), bvar(2), bvar(1)]),
                      bvar(0),
                    ]),
                    app(c('Bot.bot', [one]), [
                      app(bvar(2), [bvar(0)]),
                      app(bvar(1), [bvar(0)]),
                    ]),
                  ]),
                ),
                'instImplicit',
              ),
            ),
          ),
          [
            // Bot : Type → Type
            {
              'name': 'Bot',
              'kind': 'inductive',
              'module': 'Mathlib.Order.Notation',
              'levelParams': <String>[],
              'type': pi('α', type, type),
            },
            // Bot.bot : {α : Type} → [self : Bot α] → α
            {
              'name': 'Bot.bot',
              'kind': 'definition',
              'module': 'Mathlib.Order.Notation',
              'levelParams': <String>[],
              'type': pi(
                'α',
                type,
                pi('self', app(bot, [bvar(0)]), bvar(1), 'instImplicit'),
                'implicit',
              ),
            },
            // Pi.instBot : {ι : Type} → {β : ι → Type} →
            //   [inst : ∀ i, Bot (β i)] → Bot (∀ i, β i)
            {
              'name': 'Pi.instBot',
              'kind': 'definition',
              'module': 'Mathlib.Order.Notation',
              'levelParams': <String>[],
              'instanceReducible': true,
              'type': pi(
                'ι',
                type,
                pi(
                  'β',
                  pi('a', bvar(0), type),
                  pi(
                    'inst',
                    pi(
                      'i',
                      bvar(1),
                      app(bot, [
                        app(bvar(1), [bvar(0)]),
                      ]),
                    ),
                    app(bot, [
                      pi('i', bvar(2), app(bvar(2), [bvar(0)])),
                    ]),
                    'instImplicit',
                  ),
                  'implicit',
                ),
                'implicit',
              ),
            },
          ],
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(
        outcome.source,
        contains('(BotBot: (j: ι) → β(j))(i) = (BotBot: β(i))'),
      );
    });

    group('a mixin binder competes with the one an extern instance is '
        'projected from (0.120.0)', () {
      // ∀ (α : Type) [l : LE α] (A B : Foo.OBot α l),
      //   @Bot.bot α (Foo.OBot.toBot A) = @Bot.bot α (Foo.OBot.toBot B)
      // (`OrderBot.ext_bot`'s, `OrderBot α [LE α]`): `B` has an argument
      // more than `Bot α`, and was not compared, so both sides read `⊥`,
      // left to search, which takes one instance for both. With [chain],
      // `A : Foo.BOrd α l` instead, the left `⊥` projected through
      // `Foo.BOrd.toOBot A` (`BoundedOrder.toOrderBot`'s chain). With
      // [orders], `B : Foo.OBot α m` at a second `[m : LE α]`, and
      // `Foo.OBot.toBot`'s `l` implicit, as Lean's projections take it.
      // With [instanceOrder], the classes take `[l : LE α]` as an instance
      // (`OrderBot α [LE α]`), which ProofLang does not print, not `(l : LE
      // α)`.
      ImportedModule imported({
        bool chain = false,
        bool orders = false,
        bool instanceOrder = false,
        // With [orders]: `A` at the order `Classical.ord α`, not at `l`.
        bool classicalOrder = false,
      }) {
        final bot = c('Bot', [one]);
        final oBot = c('Foo.OBot');
        final bOrd = c('Foo.BOrd');
        final le = c('LE', [one]);
        Object botAt(int alpha, Object order, Object inst) =>
            app(c('Bot.bot', [one]), [
              bvar(alpha),
              app(c('Foo.OBot.toBot'), [bvar(alpha), order, inst]),
            ]);
        Object botVia(Object inst) => botAt(3, bvar(2), inst);
        // `A`'s order, under [depth] binders after `α l`.
        Object firstOrder(int depth) => classicalOrder
            ? app(c('Classical.ord'), [bvar(depth + 1)])
            : bvar(depth);
        // `{α : Type} → [l : LE α] → [self : C α l] → R`, [result] under
        // `α l self`, `l` bound as [order] says.
        Object projection(
          Object cls,
          Object result, [
          String order = 'instImplicit',
        ]) => pi(
          'α',
          type,
          pi(
            'l',
            app(le, [bvar(0)]),
            pi('self', app(cls, [bvar(1), bvar(0)]), result, 'instImplicit'),
            order,
          ),
          'implicit',
        );
        // ∀ (α : Type) [l : LE α] (A : Foo.OBot α l) [m : LE α]
        //   (B : Foo.OBot α m), ⊥ (of A) = ⊥ (of B)
        Object twoOrders() => pi(
          'α',
          type,
          pi(
            'l',
            app(le, [bvar(0)]),
            pi(
              'A',
              app(oBot, [bvar(1), firstOrder(0)]),
              pi(
                'm',
                app(le, [bvar(2)]),
                pi(
                  'B',
                  app(oBot, [bvar(3), bvar(0)]),
                  app(c('Eq', [one]), [
                    bvar(4),
                    botAt(4, firstOrder(3), bvar(2)),
                    botAt(4, bvar(1), bvar(0)),
                  ]),
                ),
                'instImplicit',
              ),
            ),
            'instImplicit',
          ),
        );
        // `(α : Type) → LE α → Type`, a mixin class.
        Object mixin(String name) => {
          'name': name,
          'kind': 'inductive',
          'module': 'Foo.Defs',
          'levelParams': <String>[],
          'type': pi(
            'α',
            type,
            pi(
              'l',
              app(le, [bvar(0)]),
              type,
              instanceOrder ? 'instImplicit' : 'default',
            ),
          ),
        };
        Object oneOrder() => pi(
          'α',
          type,
          pi(
            'l',
            app(le, [bvar(0)]),
            pi(
              'A',
              app(chain ? bOrd : oBot, [bvar(1), bvar(0)]),
              pi(
                'B',
                app(oBot, [bvar(2), bvar(1)]),
                app(c('Eq', [one]), [
                  bvar(3),
                  botVia(
                    chain
                        ? app(c('Foo.BOrd.toOBot'), [bvar(3), bvar(2), bvar(1)])
                        : bvar(1),
                  ),
                  botVia(bvar(0)),
                ]),
              ),
            ),
            'instImplicit',
          ),
        );
        return LeanToIr(
          export(orders ? twoOrders() : oneOrder(), [
            // Classical.ord : (α : Type) → LE α
            {
              'name': 'Classical.ord',
              'kind': 'definition',
              'module': 'Foo.Defs',
              'levelParams': <String>[],
              'type': pi('α', type, app(le, [bvar(0)])),
            },
            mixin('Foo.BOrd'),
            // Foo.BOrd.toOBot : {α} → [l : LE α] → [self : Foo.BOrd α l]
            //   → Foo.OBot α l
            {
              'name': 'Foo.BOrd.toOBot',
              'kind': 'definition',
              'module': 'Foo.Defs',
              'levelParams': <String>[],
              'type': projection(bOrd, app(oBot, [bvar(2), bvar(1)])),
            },
            {
              'name': 'Bot',
              'kind': 'inductive',
              'module': 'Mathlib.Order.Notation',
              'levelParams': <String>[],
              'type': pi('α', type, type),
            },
            // Bot.bot : {α : Type} → [self : Bot α] → α
            {
              'name': 'Bot.bot',
              'kind': 'definition',
              'module': 'Mathlib.Order.Notation',
              'levelParams': <String>[],
              'type': pi(
                'α',
                type,
                pi('self', app(bot, [bvar(0)]), bvar(1), 'instImplicit'),
                'implicit',
              ),
            },
            mixin('Foo.OBot'),
            // Foo.OBot.toBot : {α} → [l : LE α] → [self : Foo.OBot α l]
            //   → Bot α
            {
              'name': 'Foo.OBot.toBot',
              'kind': 'definition',
              'module': 'Foo.Defs',
              'levelParams': <String>[],
              'type': projection(
                oBot,
                app(bot, [bvar(2)]),
                orders ? 'implicit' : 'instImplicit',
              ),
            },
          ]),
          module: 'X',
        ).convert();
      }

      test('beside the one used: both `⊥` stated', () {
        final r = imported();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('BotBot{'));
      });

      test('beside one the used instance is projected to, through a chain: '
          'stated (review of 0.120.0)', () {
        final r = imported(chain: true);
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, isNot(contains('(BotBot: α) = (BotBot: α)')));
        expect(outcome.source, contains('BotBot{'));
      });

      // `OrderBot.ext_bot`: `A` at `l` and `B` at `m` were told apart by the
      // order, which `Foo.OBot.toBot` does not print: both `⊥`s read
      // `BotBot{(FooOBotToBot: …)}`. Stated, the order is left to Lean where
      // the class does not print it either (as Mathlib's), and is what `A`'s
      // type says where it does.
      for (final instanceOrder in [true, false]) {
        test('at another order, the class taking it as '
            '${instanceOrder ? 'an instance' : 'an explicit parameter'}: '
            'each stated (0.123.0)', () {
          final r = imported(orders: true, instanceOrder: instanceOrder);
          expect(r.problems, isEmpty);
          final outcome = importAndCheck(r);
          expect(outcome.mismatches, isEmpty, reason: outcome.source);
          expect(outcome.source, contains('FooOBotToBot{A}'));
          expect(outcome.source, contains('FooOBotToBot{B}'));
        });
      }

      test('a classical order the stated instance gives is not refused '
          '(review of 0.123.0)', () {
        // Lean has `Foo.OBot.toBot{A}`'s order from `A`'s type, which states
        // it: no search is made, so none can miss it.
        final r = imported(
          orders: true,
          instanceOrder: true,
          classicalOrder: true,
        );
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('FooOBotToBot{A}'));
      });
    });

    test('a constant of implicit parameters only whose result is a set, '
        'applied past them, is not ascribed (review of 0.120.0)', () {
      // ∀ (α : Type) [c : Foo.C α] (a : α), @Foo.empty α c a → @Foo.empty
      // α c a, `Foo.empty : {α} → [Foo.C α] → Set α`: `Set α` only unfolds
      // to a function, so not `(FooEmpty: Set(α))(a)`.
      const zero = {'k': 'zero'};
      Object emptyAt() => app(c('Foo.empty'), [bvar(2), bvar(1), bvar(0)]);
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'c',
              app(c('Foo.C'), [bvar(0)]),
              pi('a', bvar(1), pi('h', emptyAt(), emptyAt())),
              'instImplicit',
            ),
          ),
          [
            {
              'name': 'Foo.C',
              'kind': 'inductive',
              'module': 'Foo.Defs',
              'levelParams': <String>[],
              'type': pi('α', type, type),
            },
            // Foo.empty : {α : Type} → [c : Foo.C α] → Set α
            {
              'name': 'Foo.empty',
              'kind': 'axiom',
              'module': 'Foo.Defs',
              'levelParams': <String>[],
              'type': pi(
                'α',
                type,
                pi(
                  'c',
                  app(c('Foo.C'), [bvar(0)]),
                  app(c('Set', [zero]), [bvar(1)]),
                  'instImplicit',
                ),
                'implicit',
              ),
            },
          ],
        ),
        module: 'X',
      ).convert();
      final printed = r.theorems.isEmpty
          ? '${r.problems}'
          : importAndCheck(r).source;
      expect(printed, isNot(contains('(FooEmpty: Set(α))')));
    });

    group("an order compared at a synonym of its operand's type (0.124.0)", () {
      // ∀ (α : Type) [i : LE α] (o : Foo.Opt α) (t : Foo.Top α),
      //   @op (Foo.Top α) (Foo.instLE α i) o t
      // with `Foo.Top α := Foo.Opt α` and its own order (`WithTop.le_coe`'s
      // `o ≤ ↑a`, `o : Option α`). `o ≤ t` written out is read at `o`'s
      // type, another order. With [flipped], `t` comes first, whose type is
      // the one compared at. With [reducible], `Foo.Top` is an `abbrev`,
      // which Lean's instance search sees through (`Set.Elem s`, a
      // `Subtype`): one order, not two. With [picked], the first operand is
      // `@Foo.pick (Foo.Opt α) o`, whose type `pick`'s own (`β`) does not
      // show: the importer's rule cannot see it is not the one compared at.
      ImportedModule imported(
        String op, {
        bool flipped = false,
        bool reducible = false,
        bool picked = false,
      }) {
        final le = c('LE', [one]);
        Object opt(int alpha) => app(c('Foo.Opt'), [bvar(alpha)]);
        Object top(int alpha) => app(c('Foo.Top'), [bvar(alpha)]);
        return LeanToIr(
          export(
            pi(
              'α',
              type,
              pi(
                'i',
                app(le, [bvar(0)]),
                pi(
                  'o',
                  opt(1),
                  pi(
                    't',
                    top(2),
                    app(c(op, [one]), [
                      top(3),
                      app(c('Foo.instLE'), [bvar(3), bvar(2)]),
                      if (picked)
                        app(c('Foo.pick'), [opt(3), bvar(1)])
                      else
                        bvar(flipped ? 0 : 1),
                      bvar(flipped ? 1 : 0),
                    ]),
                  ),
                ),
                'instImplicit',
              ),
            ),
            [
              // Foo.pick : {β : Type} → β → β
              {
                'name': 'Foo.pick',
                'kind': 'axiom',
                'module': 'Foo.Defs',
                'levelParams': <String>[],
                'type': pi('β', type, pi('b', bvar(0), bvar(1)), 'implicit'),
              },
              {
                'name': 'Foo.Opt',
                'kind': 'axiom',
                'module': 'Foo.Defs',
                'levelParams': <String>[],
                'type': pi('α', type, type),
              },
              // def Foo.Top (α : Type) : Type := Foo.Opt α
              {
                'name': 'Foo.Top',
                'kind': 'definition',
                'module': 'Foo.Defs',
                'levelParams': <String>[],
                if (reducible) 'reducible': true,
                'type': pi('α', type, type),
                'value': {
                  'k': 'lam',
                  'n': 'α',
                  'bi': 'default',
                  't': type,
                  'b': opt(0),
                },
              },
              // Foo.instLE : {α : Type} → [LE α] → LE (Foo.Top α)
              {
                'name': 'Foo.instLE',
                'kind': 'definition',
                'module': 'Foo.Defs',
                'levelParams': <String>[],
                'instanceReducible': true,
                'type': pi(
                  'α',
                  type,
                  pi(
                    'i',
                    app(le, [bvar(0)]),
                    app(le, [top(1)]),
                    'instImplicit',
                  ),
                  'implicit',
                ),
              },
            ],
          ),
          module: 'X',
        ).convert();
      }

      test('states the instance, whose type is the one compared at', () {
        final r = imported('LE.le');
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('le{(FooInstLE: LE(FooTop(α)))}('));
        expect(outcome.source, isNot(contains('o ≤ t')));
      });

      test('is the plain relation when the first operand is at it', () {
        final r = imported('LE.le', flipped: true);
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('t ≤ o'));
      });

      test('is refused for `≥`, which has no form at an instance', () {
        final r = imported('GE.ge');
        expect(r.theorems, isEmpty);
        expect('${r.problems}', contains("than its first operand's own"));
      });

      test('is the plain relation at a reducible synonym (review of '
          '0.124.0)', () {
        for (final (op, printed) in [('LE.le', 'o ≤ t'), ('GE.ge', 'o ≥ t')]) {
          final r = imported(op, reducible: true);
          expect(r.problems, isEmpty);
          final outcome = importAndCheck(r);
          expect(outcome.mismatches, isEmpty, reason: outcome.source);
          expect(outcome.source, contains(printed));
        }
      });

      test('is caught by the self-check where the importer cannot see it '
          '(0.125.0)', () {
        for (final op in ['LE.le', 'LT.lt', 'GE.ge', 'GT.gt']) {
          final r = imported(op, picked: true);
          expect(r.problems, isEmpty);
          final outcome = importAndCheck(r);
          expect(outcome.diagnostics, isEmpty, reason: outcome.source);
          expect(outcome.source, contains('FooPick(o)'));
          expect(outcome.mismatches, ['t'], reason: outcome.source);
        }
      });

      test('passes the self-check at a reducible synonym (0.125.0)', () {
        final r = imported('LE.le', picked: true, reducible: true);
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('FooPick(o) ≤ t'));
      });
    });

    test("a Finset's \\ at its own instance is `\\` (review of 0.119.0)", () {
      // ∀ (s t : Finset ℕ), s \ t = s \ t at `Finset.instSDiff ℕ
      // instDecidableEqNat`, a constant: the checker reads `\` at a
      // `Finset` as at a set.
      final finsetNat = app(c('Finset'), [c('Nat')]);
      Object sdiff(Object a, Object b) => app(c('SDiff.sdiff', [one]), [
        finsetNat,
        app(c('Finset.instSDiff'), [c('Nat'), c('instDecidableEqNat')]),
        a,
        b,
      ]);
      final r = LeanToIr(
        export(
          pi(
            's',
            finsetNat,
            pi(
              't',
              finsetNat,
              app(c('Eq', [one]), [
                finsetNat,
                sdiff(bvar(1), bvar(0)),
                sdiff(bvar(1), bvar(0)),
              ]),
            ),
          ),
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('s \\ t = s \\ t'));
      expect(outcome.source, isNot(contains('SDiffSdiff')));
    });

    test('another operator applied past its operands stays refused '
        '(0.76.0)', () {
      // ∀ (s : Nat → Prop) (i : Nat), (Union.union … s s) i: a pointwise
      // `∪` at a function type has no ProofLang reading.
      final r = LeanToIr(
        export(
          pi(
            's',
            pi('a', c('Nat'), prop),
            pi(
              'i',
              c('Nat'),
              app(c('Union.union', [one]), [
                pi('a', c('Nat'), prop),
                c('X.inst'),
                bvar(1),
                bvar(1),
                bvar(0),
              ]),
            ),
          ),
        ),
        module: 'X',
      ).convert();
      expect(r.theorems, isEmpty);
      expect('${r.problems}', contains('applied to 5 arguments (expected 4)'));
    });

    test("a set's \\ applied to an element stays refused (0.83.0)", () {
      // ∀ (s : Set Nat) (a : Nat), (s \ s) a: `Set α` is `α → Prop` in
      // Lean, but `(s \ s)(a)` has no ProofLang reading.
      final setNat = app(
        c('Set', [
          const {'k': 'zero'},
        ]),
        [c('Nat')],
      );
      final r = LeanToIr(
        export(
          pi(
            's',
            setNat,
            pi(
              'a',
              c('Nat'),
              app(c('SDiff.sdiff', [one]), [
                setNat,
                c('X.inst'),
                bvar(1),
                bvar(1),
                bvar(0),
              ]),
            ),
          ),
        ),
        module: 'X',
      ).convert();
      expect(r.theorems, isEmpty);
      expect('${r.problems}', contains('applied to 5 arguments (expected 4)'));
    });

    test('a sum of functions applied to a point is the sum, applied '
        '(0.152.0)', () {
      // ∀ (f : Nat → Nat) (n : Nat), (f + f) n = (f + f) n. A set's `\` is
      // another matter (the test above): it has no reading at an element.
      final functions = pi('a', c('Nat'), c('Nat'));
      final sum = app(c('HAdd.hAdd'), [
        functions,
        functions,
        functions,
        c('X.inst'),
        bvar(1),
        bvar(1),
        bvar(0),
      ]);
      final r = LeanToIr(
        export(
          pi(
            'f',
            functions,
            pi('n', c('Nat'), app(c('Eq', [one]), [c('Nat'), sum, sum])),
          ),
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.ok, isTrue, reason: outcome.source);
      expect(outcome.source, contains('(f + f)(n) = (f + f)(n)'));
    });

    test('a local applied to implicit arguments only is `@f(3)` (0.152.0; '
        'reported before)', () {
      // ∀ (f : {n : Nat} → Nat), f 3 = f 3: `f` alone would read back as
      // `f(?n)`, the `3` lost.
      final f3 = app(bvar(0), [
        {'k': 'nat', 'v': '3'},
      ]);
      final r = LeanToIr(
        export(
          pi(
            'f',
            pi('n', c('Nat'), c('Nat'), 'implicit'),
            app(c('Eq', [one]), [c('Nat'), f3, f3]),
          ),
        ),
        module: 'X',
      ).convert();
      final outcome = importAndCheck(r);
      expect(outcome.ok, isTrue, reason: outcome.source);
      expect(outcome.source, contains('@f(3) = @f(3)'));
    });

    test('a partial operator states its instance too (0.75.0)', () {
      // ∀ (α : Type) (x y : LE α) (P : (α → α → Prop) → Prop),
      //   P (@LE.le α x): `LE.ext`'s `x.le`, the relation itself, is
      // `le{x}`.
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'x',
              app(c('LE', [one]), [bvar(0)]),
              pi(
                'y',
                app(c('LE', [one]), [bvar(1)]),
                pi(
                  'P',
                  pi('r', pi('a', bvar(2), pi('b', bvar(3), prop)), prop),
                  app(bvar(0), [
                    app(c('LE.le', [one]), [bvar(3), bvar(2)]),
                  ]),
                ),
                'instImplicit',
              ),
              'instImplicit',
            ),
          ),
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('P(le{x})'));
    });

    test('an `LT` binder provides no `≤` (0.75.0)', () {
      // ∀ (α : Type) [p : Preorder α] [t : LT α] (a : α),
      //   @LE.le α (@Preorder.toLE α p) a a: only `p` provides `≤`, so it
      // is `a ≤ a`, not stated.
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'p',
              app(c('Preorder', [one]), [bvar(0)]),
              pi(
                't',
                app(c('LT', [one]), [bvar(1)]),
                pi(
                  'a',
                  bvar(2),
                  app(c('LE.le', [one]), [
                    bvar(3),
                    app(c('Preorder.toLE'), [bvar(3), bvar(2)]),
                    bvar(0),
                    bvar(0),
                  ]),
                ),
                'instImplicit',
              ),
              'instImplicit',
            ),
          ),
          [
            {
              'name': 'Preorder.toLE',
              'kind': 'definition',
              'module': 'Mathlib.Order.Defs.PartialOrder',
              'levelParams': <String>[],
              'type': pi(
                'α',
                type,
                pi(
                  'self',
                  app(c('Preorder', [one]), [bvar(0)]),
                  app(c('LE', [one]), [bvar(1)]),
                  'instImplicit',
                ),
                'implicit',
              ),
            },
          ],
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('a ≤ a'));
      expect(outcome.source, isNot(contains('le{')));
    });

    test('a `LinearOrder` may provide an extern\'s `Max` (0.75.0)', () {
      // X.f : {α : Type} → [Max α] → α → α. ∀ (α : Type) [m : Max α]
      //   [l : LinearOrder α] (a : α), @X.f α m a = a: `l` provides a
      // `Max` too, so `m` is stated.
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'm',
              app(c('Max', [one]), [bvar(0)]),
              pi(
                'l',
                app(c('LinearOrder', [one]), [bvar(1)]),
                pi(
                  'a',
                  bvar(2),
                  app(c('Eq', [one]), [
                    bvar(3),
                    app(c('X.f'), [bvar(3), bvar(2), bvar(0)]),
                    bvar(0),
                  ]),
                ),
                'instImplicit',
              ),
              'instImplicit',
            ),
          ),
          [
            {
              'name': 'X.f',
              'kind': 'definition',
              'module': 'X.Defs',
              'levelParams': <String>[],
              'type': pi(
                'α',
                type,
                pi(
                  'inst',
                  app(c('Max', [one]), [bvar(0)]),
                  pi('a', bvar(1), bvar(2)),
                  'instImplicit',
                ),
                'implicit',
              ),
            },
          ],
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('XF{m}(a) = a'));
    });

    test('an explicit binder of a class is an instance (0.57.0)', () {
      // ∀ (α : Type) (x : Preorder α) (a : α), @LE.le α (… x) a a: Lean
      // takes `x` as a local instance (the generated Lean's `(inst : Group
      // G)` is one), so `a ≤ a` means it.
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'x',
              app(c('Preorder', [one]), [bvar(0)]),
              pi(
                'a',
                bvar(1),
                app(c('LE.le', [one]), [
                  bvar(2),
                  app(c('Preorder.toLE', [one]), [bvar(2), bvar(1)]),
                  bvar(0),
                  bvar(0),
                ]),
              ),
            ),
          ),
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      expect(r.theorems, hasLength(1));
      // Since 0.60.0 an instance entry, as the elaborator reads it back
      // (the self-check agrees), still passed by name.
      expect(r.theorems.single.context[1].kind, ContextKind.instance);
      expect(
        (r.theorems.single.proof as IrTacticProof).text,
        contains('X.t α x'),
      );
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
    });

    test('two instances no operator uses are fine (0.57.0)', () {
      // ∀ (α : Type) [x y : Preorder α], True: no operator to be ambiguous.
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'x',
              app(c('Preorder', [one]), [bvar(0)]),
              pi(
                'y',
                app(c('Preorder', [one]), [bvar(1)]),
                c('True'),
                'instImplicit',
              ),
              'instImplicit',
            ),
          ),
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      expect(r.theorems, hasLength(1));
    });

    test('an operator beside an operator-free instance is fine (0.57.0)', () {
      // ∀ (α : Type) [x : Preorder α] [t : TopologicalSpace α] (a : α),
      //   @LE.le α (@Preorder.toLE α x) a a: a topology provides no `≤`.
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'x',
              app(c('Preorder', [one]), [bvar(0)]),
              pi(
                't',
                app(c('TopologicalSpace', [one]), [bvar(1)]),
                pi(
                  'a',
                  bvar(2),
                  app(c('LE.le', [one]), [
                    bvar(3),
                    app(c('Preorder.toLE', [one]), [bvar(3), bvar(2)]),
                    bvar(0),
                    bvar(0),
                  ]),
                ),
                'instImplicit',
              ),
              'instImplicit',
            ),
          ),
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      expect(r.theorems, hasLength(1));
    });

    test('negation at an explicit instance states it (0.139.0)', () {
      // ∀ (α : Type) (x y : Neg α) (a : α), @Neg.neg α x a = @Neg.neg α y a:
      // `-a` would not say which (refused from 0.57.0).
      Object negationAt(int instance) =>
          app(c('Neg.neg', [one]), [bvar(3), bvar(instance), bvar(0)]);
      ImportedModule imported({required bool stateInstances}) => LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'x',
              app(c('Neg', [one]), [bvar(0)]),
              pi(
                'y',
                app(c('Neg', [one]), [bvar(1)]),
                pi(
                  'a',
                  bvar(2),
                  app(c('Eq', [one]), [bvar(3), negationAt(2), negationAt(1)]),
                ),
              ),
            ),
          ),
          [
            {
              'name': 'Neg',
              'kind': 'inductive',
              'module': 'Init.Prelude',
              'levelParams': <String>[],
              'type': pi('α', type, type),
            },
            // Neg.neg : {α : Type} → [self : Neg α] → α → α
            {
              'name': 'Neg.neg',
              'kind': 'definition',
              'module': 'Init.Prelude',
              'levelParams': <String>[],
              'type': pi(
                'α',
                type,
                pi(
                  'self',
                  app(c('Neg', [one]), [bvar(0)]),
                  pi('a', bvar(1), bvar(2)),
                  'instImplicit',
                ),
                'implicit',
              ),
            },
          ],
        ),
        module: 'X',
        stateLocalInstances: stateInstances,
      ).convert();
      final r = imported(stateInstances: true);
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('NegNeg{x}(a) = NegNeg{y}(a)'));
      // Offline verification still refuses it: its source may say `-a`,
      // which would then read as another statement.
      final offline = imported(stateInstances: false);
      expect(offline.theorems, isEmpty);
      expect('${offline.problems}', contains('two instances may provide it'));
    });

    test('a partial heterogeneous operator takes its own operand type', () {
      // `@HPow.hPow ℝ ℕ ℝ inst x` is `λ y: ℕ, x ^ y` (ℕ, the second type
      // argument), not `λ y: ℝ, …` (rpow).
      Map<String, Object?> constant(String name, Object type) => {
        'name': name,
        'kind': 'definition',
        'module': 'X.Defs',
        'levelParams': <String>[],
        'type': type,
      };
      final ir = LeanToIr(
        export(c('True'), [
          constant('X.x', c('Real')),
          constant('X.inst', prop),
        ]),
        module: 'X',
      );
      final t = ir.termOf(
        app(c('HPow.hPow', [one, one, one]), [
          c('Real'),
          c('Nat'),
          c('Real'),
          c('X.inst'),
          c('X.x'),
        ]),
      );
      expect(t, isA<IrLam>());
      expect(((t as IrLam).binder.type as IrConst).ref.name, anyOf('ℕ', 'Nat'));
    });

    test('a motive (a function type into Prop) prints with its binder', () {
      // ∀ (α : Type) (q : α → Prop) (motive : (x : α) → q x → Prop), True
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'q',
              pi('a', bvar(0), prop),
              pi(
                'motive',
                pi('x', bvar(1), pi('hx', app(bvar(1), [bvar(0)]), prop)),
                c('True'),
              ),
            ),
          ),
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      // Not `q(x) → Prop`, which reads back as an implication.
      expect(outcome.source, contains('(hx: q(x)) → Prop'));
    });

    test('an eliminator imports, its motive stated (0.82.0); a premise '
        'with implicit binders too (0.77.0)', () {
      // X.elim {motive : Nat → Type} (n : Nat) : motive n — an
      // eliminator; ∀ (p : Nat → Type) (n : Nat), @X.elim p n = @X.elim p
      // n. Refused since 0.52.0: no checker infers the motive.
      final use = app(c('X.elim'), [bvar(1), bvar(0)]);
      final elim = LeanToIr(
        export(
          pi(
            'p',
            pi('x', c('Nat'), type),
            pi(
              'n',
              c('Nat'),
              app(c('Eq', [one]), [
                app(bvar(1), [bvar(0)]),
                use,
                use,
              ]),
            ),
          ),
          [
            {
              'name': 'X.elim',
              'kind': 'definition',
              'module': 'X.Defs',
              'levelParams': <String>[],
              'type': pi(
                'motive',
                pi('x', c('Nat'), type),
                pi('n', c('Nat'), app(bvar(1), [bvar(0)])),
                'implicit',
              ),
            },
          ],
        ),
        module: 'X',
      ).convert();
      expect(elim.problems, isEmpty);
      final elimOutcome = importAndCheck(elim);
      expect(elimOutcome.mismatches, isEmpty, reason: elimOutcome.source);
      expect(elimOutcome.source, contains('XElim{motive := p}(n)'));
      // The motive after an explicit argument, X.on (n : Nat) {motive : Nat →
      // Type} (h : motive n) : motive n, as `Order.IsPredLimit.recOn`'s: its
      // braces come where it does (0.147.0).
      final on = LeanToIr(
        export(
          pi(
            'p',
            pi('x', c('Nat'), type),
            pi(
              'n',
              c('Nat'),
              pi(
                'h',
                app(bvar(1), [bvar(0)]),
                app(c('Eq', [one]), [
                  app(bvar(2), [bvar(1)]),
                  app(c('X.on'), [bvar(1), bvar(2), bvar(0)]),
                  bvar(0),
                ]),
              ),
            ),
          ),
          [
            {
              'name': 'X.on',
              'kind': 'definition',
              'module': 'X.Defs',
              'levelParams': <String>[],
              'type': pi(
                'n',
                c('Nat'),
                pi(
                  'motive',
                  pi('x', c('Nat'), type),
                  pi('h', app(bvar(0), [bvar(1)]), app(bvar(1), [bvar(2)])),
                  'implicit',
                ),
              ),
            },
          ],
        ),
        module: 'X',
      ).convert();
      expect(on.problems, isEmpty);
      final onOutcome = importAndCheck(on);
      expect(onOutcome.mismatches, isEmpty, reason: onOutcome.source);
      expect(onOutcome.source, contains('XOn(n){motive := p}(h)'));
      // A motive that heads no result as a family (`X.casesOn {motive :
      // Prop} : motive`) cannot be stated: still refused.
      final unstated = LeanToIr(
        export(pi('h', c('X.casesOn'), c('True')), [
          {
            'name': 'X.casesOn',
            'kind': 'definition',
            'module': 'X.Defs',
            'levelParams': <String>[],
            'type': pi('motive', prop, bvar(0), 'implicit'),
          },
        ]),
        module: 'X',
      ).convert();
      expect(unstated.theorems, isEmpty);
      expect(
        unstated.problems.map((p) => p.message).join(),
        contains('motive cannot be stated'),
      );
      // An eliminator applied short of its motive has no spelling.
      final short = LeanToIr(
        export(
          pi(
            'f',
            pi('m', pi('x', c('Nat'), type), pi('n', c('Nat'), type)),
            app(c('Eq', [one]), [
              pi('m', pi('x', c('Nat'), type), pi('n', c('Nat'), type)),
              bvar(0),
              c('X.elim'),
            ]),
          ),
          [
            {
              'name': 'X.elim',
              'kind': 'definition',
              'module': 'X.Defs',
              'levelParams': <String>[],
              'type': pi(
                'motive',
                pi('x', c('Nat'), type),
                pi('n', c('Nat'), app(bvar(1), [bvar(0)])),
                'implicit',
              ),
            },
          ],
        ),
        module: 'X',
      ).convert();
      expect(
        const ImportPrinter().unprintable(short).values.join(),
        contains('without its motive'),
      );
      // ∀ (h : ∀ {p : Prop}, p → p) (k : ∀ ⦃q : Prop⦄, q → q), True: since
      // 0.77.0 written `∀ {p: Prop}:` and `∀ ⦃q: Prop⦄:`, and in Lean
      // `∀ {p : Prop}, …`, so the citation meets the same type (refused
      // since 0.52.0).
      final implicit = LeanToIr(
        export(
          pi(
            'h',
            pi('p', prop, pi('hp', bvar(0), bvar(1)), 'implicit'),
            pi(
              'k',
              pi('q', prop, pi('hq', bvar(0), bvar(1)), 'strictImplicit'),
              c('True'),
            ),
          ),
        ),
        module: 'X',
      ).convert();
      expect(implicit.problems, isEmpty);
      final outcome = importAndCheck(implicit);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('h: (∀ {p: Prop}: p → p)'));
      expect(outcome.source, contains('k: (∀ ⦃q: Prop⦄: q → q)'));
      // A Π of data with an implicit binder (∀ (f : ∀ {n : Nat}, Nat),
      // True): `{n: ℕ} → ℕ` since 0.79.0 (unprintable since 0.77.0).
      final data = LeanToIr(
        export(pi('f', pi('n', c('Nat'), c('Nat'), 'implicit'), c('True'))),
        module: 'X',
      ).convert();
      final dataOutcome = importAndCheck(data);
      expect(dataOutcome.mismatches, isEmpty, reason: dataOutcome.source);
      expect(dataOutcome.source, contains('f: {n: ℕ} → ℕ'));
    });

    group('lattice imports (0.60.0)', () {
      Map<String, Object?> constant(String name, Object type) => {
        'name': name,
        'kind': 'definition',
        'module': 'X.Defs',
        'levelParams': <String>[],
        'type': type,
      };
      // `C : Type → Type`, a class outside the prelude.
      final classC = constant('X.C', pi('α', type, type));
      // `Max.max : {α : Type} → [Max α] → α → α → α`.
      final maxMax = constant(
        'Max.max',
        pi(
          'α',
          type,
          pi(
            'self',
            app(c('Max'), [bvar(0)]),
            pi('a', bvar(1), pi('b', bvar(2), bvar(3))),
            'instImplicit',
          ),
          'implicit',
        ),
      );
      final maxClass = constant('Max', pi('α', type, type));

      LeanExport exportOf(String name, Object type, List<Object> constants) =>
          LeanExport.fromJson({
            'version': 1,
            'module': 'X.Thms',
            'declarations': [
              {
                'name': name,
                'kind': 'theorem',
                'levelParams': <String>[],
                'type': type,
              },
            ],
            'constants': constants,
          });

      // An instance binder of a class outside the prelude, named in the
      // source (`x`: a context entry) or not (Lean's inaccessible `inst✝`,
      // which ends the context: a `∀` in the statement). Either way it
      // reads back as an instance only if `C` is an `extern class`.
      for (final (binder, form) in [
        ('x', 'x: XC(α)'),
        ('inst._@.X._hyg.1', '∀ x: XC(α)'),
      ]) {
        test('an instance binder makes its extern a class: $form', () {
          // ∀ (α : Type) [binder : X.C α], True
          final r = LeanToIr(
            exportOf(
              'X.t',
              pi(
                'α',
                type,
                pi(binder, app(c('X.C'), [bvar(0)]), c('True'), 'instImplicit'),
              ),
              [classC],
            ),
            module: 'X',
          ).convert();
          expect(r.problems, isEmpty);
          expect(r.externs.single.isClass, isTrue);
          final outcome = importAndCheck(r);
          expect(outcome.mismatches, isEmpty, reason: outcome.source);
          expect(outcome.source, contains('extern class XC'));
          expect(outcome.source, contains(form));
        });
      }

      test('a theorem named like a prelude constant keeps its namespace', () {
        // `Mono.max : True`: as `max` it would shadow the prelude's `max`.
        final r = LeanToIr(
          exportOf('Mono.max', c('True'), const []),
          module: 'X',
        ).convert();
        expect(r.theorems.single.ref.name, 'Mono_max');
      });

      test('so does one named like an operator\'s instance form (0.75.0)', () {
        // `LT.lt.le : True`: as `le` it would shadow `le{x}(a, b)`.
        final r = LeanToIr(
          exportOf('LT.lt.le', c('True'), const []),
          module: 'X',
        ).convert();
        expect(r.theorems.single.ref.name, 'lt_le');
      });

      test('`max` at an instance built from the arguments states it '
          '(0.75.0; refused before)', () {
        // ∀ (α : Type) (f : Nat → Max α) (a : α), @Max.max α (f 0) a a = a:
        // `max(a, a)` would mean the instance Lean's search finds, not `f 0`,
        // so it is `max{f(0)}(a, a)`.
        final r = LeanToIr(
          exportOf(
            'X.t',
            pi(
              'α',
              type,
              pi(
                'f',
                pi('n', c('Nat'), app(c('Max'), [bvar(1)])),
                pi(
                  'a',
                  bvar(1),
                  app(c('Eq', [one]), [
                    bvar(2),
                    app(c('Max.max'), [
                      bvar(2),
                      app(bvar(1), [
                        {'k': 'nat', 'v': '0'},
                      ]),
                      bvar(0),
                      bvar(0),
                    ]),
                    bvar(0),
                  ]),
                ),
              ),
            ),
            [maxClass, maxMax, constant('Nat', type)],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('max{f(0)}(a, a) = a'));
        // The prelude's class, no extern.
        expect(outcome.source, isNot(contains('extern')));
      });

      test('a constant named like a prelude one it is not is renamed '
          '(0.131.0)', () {
        // ∀ (n : Nat), Nat.Prime n → Prime n: the prelude's `Prime` is
        // `Nat.Prime`; Mathlib's root `Prime`, under that name, shadowed it
        // (`Prime(n) → Prime(n)`), in every theorem of the module.
        final predicate = pi('n', c('Nat'), prop);
        final r = LeanToIr(
          exportOf(
            'X.t',
            pi(
              'n',
              c('Nat'),
              pi(
                'h',
                app(c('Nat.Prime'), [bvar(0)]),
                app(c('Prime'), [bvar(1)]),
              ),
            ),
            [constant('Nat.Prime', predicate), constant('Prime', predicate)],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('extern rootPrime'));
        expect(outcome.source, contains('h: Prime(n)'));
        expect(outcome.source, contains(': rootPrime(n)'));
      });

      group("a Finset's own order and lattice are its set operators "
          '(0.131.0)', () {
        Object finset(Object element) => app(c('Finset'), [element]);
        final decidable = app(c('DecidableEq'), [bvar(0)]);
        // `Finset.instMax : {α : Type} → [DecidableEq α] → Max (Finset α)`.
        Map<String, Object?> lattice(String name, String cls) => constant(
          name,
          pi(
            'α',
            type,
            pi('d', decidable, app(c(cls), [finset(bvar(1))]), 'instImplicit'),
            'implicit',
          ),
        );
        final constants = [
          maxClass,
          maxMax,
          lattice('Finset.instMax', 'Max'),
          constant('Classical.decEq', pi('α', type, decidable)),
        ];

        // ∀ (α : Type) [d : DecidableEq α] [d' …, with two] (s t : Finset
        // α), s ≤ max s t, the instance of `max` holding `union`'s
        // DecidableEq, and `≤` at `Finset.instPartialOrder`.
        ImportedModule imported({
          bool two = false,
          bool classical = false,
          bool stateLocalInstances = true,
        }) {
          final alpha = bvar(two ? 4 : 3);
          final order = app(c('Preorder.toLE', [one]), [
            finset(alpha),
            app(c('PartialOrder.toPreorder', [one]), [
              finset(alpha),
              app(c('Finset.instPartialOrder'), [alpha]),
            ]),
          ]);
          final equality = classical
              ? app(c('Classical.decEq'), [alpha])
              : bvar(2);
          final union = app(c('Max.max'), [
            finset(alpha),
            app(c('Finset.instMax'), [alpha, equality]),
            bvar(1),
            bvar(0),
          ]);
          final statement = pi(
            's',
            finset(bvar(two ? 2 : 1)),
            pi(
              't',
              finset(bvar(two ? 3 : 2)),
              app(c('LE.le', [one]), [finset(alpha), order, bvar(1), union]),
            ),
          );
          return LeanToIr(
            exportOf(
              'X.t',
              pi(
                'α',
                type,
                pi(
                  'd',
                  decidable,
                  two
                      ? pi(
                          "d'",
                          app(c('DecidableEq'), [bvar(1)]),
                          statement,
                          'instImplicit',
                        )
                      : statement,
                  'instImplicit',
                ),
              ),
              constants,
            ),
            module: 'X',
            stateLocalInstances: stateLocalInstances,
          ).convert();
        }

        test('read as `⊆` and `∪`', () {
          final r = imported();
          expect(r.problems, isEmpty);
          final outcome = importAndCheck(r);
          expect(outcome.mismatches, isEmpty, reason: outcome.source);
          expect(outcome.source, contains('s ⊆ s ∪ t'));
        });

        test('`⊆` not at a synonym of its operand\'s type', () {
          // ∀ (α : Type) (x y : Foo α), @LE.le (Finset α) … x y, with `Foo α
          // := Finset α`: written `x ⊆ y`, it is read at `Foo α`.
          final foo = app(c('Foo'), [bvar(0)]);
          final alpha = bvar(2);
          final r = LeanToIr(
            exportOf(
              'X.t',
              pi(
                'α',
                type,
                pi(
                  'x',
                  foo,
                  pi(
                    'y',
                    app(c('Foo'), [bvar(1)]),
                    app(c('LE.le', [one]), [
                      finset(alpha),
                      app(c('Preorder.toLE', [one]), [
                        finset(alpha),
                        app(c('PartialOrder.toPreorder', [one]), [
                          finset(alpha),
                          app(c('Finset.instPartialOrder'), [alpha]),
                        ]),
                      ]),
                      bvar(1),
                      bvar(0),
                    ]),
                  ),
                ),
              ),
              [
                {
                  'name': 'Foo',
                  'kind': 'definition',
                  'module': 'Foo.Defs',
                  'levelParams': <String>[],
                  'type': pi('α', type, type),
                  'value': {
                    'k': 'lam',
                    'n': 'α',
                    'bi': 'default',
                    't': type,
                    'b': finset(bvar(0)),
                  },
                },
              ],
            ),
            module: 'X',
          ).convert();
          expect(importAndCheck(r).source, isNot(contains('x ⊆ y')));
        });

        test('`∪` not where search may take another DecidableEq', () {
          final outcome = importAndCheck(imported(two: true));
          expect(outcome.source, isNot(contains('∪')));
          expect(outcome.source, contains('max{'));
        });

        test('`∪` not at a classical DecidableEq', () {
          final r = imported(classical: true);
          expect(importAndCheck(r).source, isNot(contains('∪')));
        });

        test('`∪` at any of them for offline verification', () {
          for (final two in [false, true]) {
            final r = imported(two: two, stateLocalInstances: false);
            expect(
              importAndCheck(r).source,
              contains('s ⊆ s ∪ t'),
              reason: 'two: $two',
            );
          }
        });
      });

      // ∀ (α : Type) (a : α), @X.pickC α inst a = a, with `inst` a classical
      // instance (`Classical.dec…`, which Lean's search does not find
      // outside `open Classical`) itself, or inside another instance:
      // stated (since 0.75.0; refused since 0.65.0), so Lean is given it.
      // `Classical.decC : (α : Type) → X.C α`; `X.wrap : {α : Type} → Nat
      // → X.C α` at `Classical.someNat : Nat`.
      final decC = constant(
        'Classical.decC',
        pi('α', type, app(c('X.C'), [bvar(0)])),
      );
      final wrap = constant(
        'X.wrap',
        pi('α', type, pi('n', c('Nat'), app(c('X.C'), [bvar(1)])), 'implicit'),
      );
      final someNat = constant('Classical.someNat', c('Nat'));
      for (final (form, instance, printed) in [
        (
          'itself',
          app(c('Classical.decC'), [bvar(1)]),
          'XPickC{ClassicalDecC(α)}(a) = a',
        ),
        (
          'inside another term',
          app(c('X.wrap'), [bvar(1), c('Classical.someNat')]),
          'XPickC{(XWrap(ClassicalSomeNat): XC(α))}(a) = a',
        ),
      ]) {
        test('a classical instance is stated, $form (0.75.0)', () {
          final pickC = constant(
            'X.pickC',
            pi(
              'α',
              type,
              pi(
                'inst',
                app(c('X.C'), [bvar(0)]),
                pi('a', bvar(1), bvar(2)),
                'instImplicit',
              ),
              'implicit',
            ),
          );
          final r = LeanToIr(
            exportOf(
              'X.t',
              pi(
                'α',
                type,
                pi(
                  'a',
                  bvar(0),
                  app(c('Eq', [one]), [
                    bvar(1),
                    app(c('X.pickC'), [bvar(1), instance, bvar(0)]),
                    bvar(0),
                  ]),
                ),
              ),
              [classC, pickC, decC, wrap, someNat],
            ),
            module: 'X',
          ).convert();
          expect(r.problems, isEmpty);
          final outcome = importAndCheck(r);
          expect(outcome.mismatches, isEmpty, reason: outcome.source);
          expect(outcome.source, contains(printed));
        });
      }

      test('a classical instance inside a λ is stated, and reads back '
          '(0.75.0)', () {
        // X.pickF : {α : Type} → [inst : (n : Nat) → X.C α] → α → α (a
        // family of instances, as a `DecidablePred`), at
        // `fun n => Classical.decC α`: `XPickF{(λ n ∈ ℕ ↦ …)}`.
        final pickF = constant(
          'X.pickF',
          pi(
            'α',
            type,
            pi(
              'inst',
              pi('n', c('Nat'), app(c('X.C'), [bvar(1)])),
              pi('a', bvar(1), bvar(2)),
              'instImplicit',
            ),
            'implicit',
          ),
        );
        final r = LeanToIr(
          exportOf(
            'X.t',
            pi(
              'α',
              type,
              pi(
                'a',
                bvar(0),
                app(c('Eq', [one]), [
                  bvar(1),
                  app(c('X.pickF'), [
                    bvar(1),
                    {
                      'k': 'lam',
                      'n': 'n',
                      'bi': 'default',
                      't': c('Nat'),
                      'b': app(c('Classical.decC'), [bvar(2)]),
                    },
                    bvar(0),
                  ]),
                  bvar(0),
                ]),
              ),
            ),
            [classC, pickF, decC],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(
          outcome.source,
          contains('XPickF{(λ n ∈ ℕ ↦ ClassicalDecC(α))}(a) = a'),
        );
      });

      test('an imported definition at an instance built from the arguments '
          'states it (0.75.0; refused since 0.65.0)', () {
        // def X.pick {α : Type} [X.C α] (a : α) : α := a, and
        // ∀ (α : Type) (f : Nat → X.C α) (a : α), @X.pick α (f 0) a = a:
        // its generated Lean leaves an instance to search, as an extern's
        // (`propEquivPUnit`'s `@equivPUnit p (uniqueProp h)`), so this one
        // is stated, `pick{f(0)}(a)`.
        final pickType = pi(
          'α',
          type,
          pi(
            'inst',
            app(c('X.C'), [bvar(0)]),
            pi('a', bvar(1), bvar(2)),
            'instImplicit',
          ),
          'implicit',
        );
        final r = LeanToIr(
          LeanExport.fromJson({
            'version': 1,
            'module': 'X.Thms',
            'declarations': [
              {
                'name': 'X.pick',
                'kind': 'definition',
                'levelParams': <String>[],
                'type': pickType,
                'value': {
                  'k': 'lam',
                  'n': 'α',
                  'bi': 'implicit',
                  't': type,
                  'b': {
                    'k': 'lam',
                    'n': 'inst',
                    'bi': 'instImplicit',
                    't': app(c('X.C'), [bvar(0)]),
                    'b': {
                      'k': 'lam',
                      'n': 'a',
                      'bi': 'default',
                      't': bvar(1),
                      'b': bvar(0),
                    },
                  },
                },
              },
              {
                'name': 'X.t',
                'kind': 'theorem',
                'levelParams': <String>[],
                'type': pi(
                  'α',
                  type,
                  pi(
                    'f',
                    pi('n', c('Nat'), app(c('X.C'), [bvar(1)])),
                    pi(
                      'a',
                      bvar(1),
                      app(c('Eq', [one]), [
                        bvar(2),
                        app(c('X.pick'), [
                          bvar(2),
                          app(bvar(1), [
                            {'k': 'nat', 'v': '0'},
                          ]),
                          bvar(0),
                        ]),
                        bvar(0),
                      ]),
                    ),
                  ),
                ),
              },
            ],
            'constants': [classC, constant('Nat', type)],
          }),
          module: 'X',
        ).convert();
        expect(r.definitions.map((d) => d.ref.name), ['pick']);
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('pick{f(0)}(a) = a'));
      });

      test('a decidability instance built from the arguments is fine', () {
        // ∀ (α : Type) (p : α → Prop) (d : DecidablePred p) (s : Finset α),
        //   Finset.filter p s = s, `@Finset.filter α p d s`: `d` is an
        // argument, but any decidability instance means the same.
        final finset = constant('Finset', pi('α', type, type));
        final filter = constant(
          'Finset.filter',
          pi(
            'α',
            type,
            pi(
              'p',
              pi('a', bvar(0), prop),
              pi(
                'inst',
                app(c('DecidablePred'), [bvar(1), bvar(0)]),
                pi(
                  's',
                  app(c('Finset'), [bvar(2)]),
                  app(c('Finset'), [bvar(3)]),
                ),
                'instImplicit',
              ),
            ),
            'implicit',
          ),
        );
        final decidablePred = constant(
          'DecidablePred',
          pi('α', type, pi('p', pi('a', bvar(0), prop), type), 'implicit'),
        );
        final r = LeanToIr(
          exportOf(
            'X.t',
            pi(
              'α',
              type,
              pi(
                'p',
                pi('a', bvar(0), prop),
                pi(
                  'd',
                  app(c('DecidablePred'), [bvar(1), bvar(0)]),
                  pi(
                    's',
                    app(c('Finset'), [bvar(2)]),
                    app(c('Eq', [one]), [
                      app(c('Finset'), [bvar(3)]),
                      app(c('Finset.filter'), [
                        bvar(3),
                        bvar(2),
                        bvar(1),
                        bvar(0),
                      ]),
                      bvar(0),
                    ]),
                  ),
                ),
              ),
            ),
            [finset, filter, decidablePred],
          ),
          module: 'X',
        ).convert();
        expect(
          '${r.problems}',
          isNot(contains('at an instance built from the arguments')),
        );
        expect(r.theorems, hasLength(1), reason: '${r.problems}');
        // At a predicate that is no λ, by name (since 0.130.0).
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('finsetFilter(p, s) = s'));
      });

      group('a decidability instance search does not find (0.133.0)', () {
        Object decides(Object at, Object predicate) =>
            app(c('DecidablePred'), [at, predicate]);
        final constants = [
          constant('Finset', pi('α', type, type)),
          constant(
            'DecidablePred',
            pi('α', type, pi('p', pi('a', bvar(0), prop), type), 'implicit'),
          ),
          constant(
            'Finset.filter',
            pi(
              'α',
              type,
              pi(
                'p',
                pi('a', bvar(0), prop),
                pi(
                  'inst',
                  decides(bvar(1), bvar(0)),
                  pi(
                    's',
                    app(c('Finset'), [bvar(2)]),
                    app(c('Finset'), [bvar(3)]),
                  ),
                  'instImplicit',
                ),
              ),
              'implicit',
            ),
          ),
        ];
        ImportedModule imported(
          Object statement, {
          bool stateLocalInstances = true,
        }) => LeanToIr(
          exportOf('X.t', statement, constants),
          module: 'X',
          stateLocalInstances: stateLocalInstances,
        ).convert();

        // ∀ (α : Type) (p : α → Prop) (h d : DecidablePred p)
        //   (s : Finset α), @Finset.filter α p _ s = s, at `h` or `d`.
        Object ofTwo({required bool latest}) => pi(
          'α',
          type,
          pi(
            'p',
            pi('a', bvar(0), prop),
            pi(
              'h',
              decides(bvar(1), bvar(0)),
              pi(
                'd',
                decides(bvar(2), bvar(1)),
                pi(
                  's',
                  app(c('Finset'), [bvar(3)]),
                  app(c('Eq', [one]), [
                    app(c('Finset'), [bvar(4)]),
                    app(c('Finset.filter'), [
                      bvar(4),
                      bvar(3),
                      bvar(latest ? 1 : 2),
                      bvar(0),
                    ]),
                    bvar(0),
                  ]),
                ),
              ),
            ),
          ),
        );

        test('is refused: the earlier of two', () {
          // `Finset.filter_congr_decidable`, whose sides read alike.
          final r = imported(ofTwo(latest: false));
          expect(r.theorems, isEmpty);
          expect('${r.problems}', contains('where search takes d'));
        });

        test('but not the latest, nor for offline verification', () {
          expect(imported(ofTwo(latest: true)).theorems, hasLength(1));
          // Any of them means the same, and nothing is checked by Lean.
          final offline = imported(
            ofTwo(latest: false),
            stateLocalInstances: false,
          );
          expect(offline.theorems, hasLength(1));
        });

        // ∀ (α : Type) (r : α → α → Prop) (h : …) (d : …) (a : α)
        //   (s : Finset α), @Finset.filter α p inst s = s, with the types
        // of `h` and `d`, `p` and `inst` given: `α`, `r`, `h`, `d`, `a` and
        // `s` are the variables 5 to 0 in the last two.
        Object ofRelation({
          required Object h,
          required Object d,
          required Object p,
          required Object inst,
        }) => pi(
          'α',
          type,
          pi(
            'r',
            pi('x', bvar(0), pi('y', bvar(1), prop)),
            pi(
              'h',
              h,
              pi(
                'd',
                d,
                pi(
                  'a',
                  bvar(3),
                  pi(
                    's',
                    app(c('Finset'), [bvar(4)]),
                    app(c('Eq', [one]), [
                      app(c('Finset'), [bvar(5)]),
                      app(c('Finset.filter'), [bvar(5), p, inst, bvar(0)]),
                      bvar(0),
                    ]),
                  ),
                ),
              ),
            ),
          ),
        );
        // (x y : α) → Decidable (r x y), `r` and `α` at these indices.
        Object everyPair(int r, int alpha) => pi(
          'x',
          bvar(alpha),
          pi(
            'y',
            bvar(alpha + 1),
            app(c('Decidable'), [
              app(bvar(r + 2), [bvar(1), bvar(0)]),
            ]),
          ),
        );
        Object lam(Object body) => {
          'k': 'lam',
          'n': 'x',
          'bi': 'default',
          't': bvar(5),
          'b': body,
        };

        test('is refused: the earlier of two, applied', () {
          // `h a` decides `r a`, as `d a` does.
          final r = imported(
            ofRelation(
              h: everyPair(0, 1),
              d: everyPair(1, 2),
              p: app(bvar(4), [bvar(1)]),
              inst: app(bvar(3), [bvar(1)]),
            ),
          );
          expect(r.theorems, isEmpty);
          expect('${r.problems}', contains('where search takes d'));
        });

        test('is refused: the earlier of two, applied under a λ', () {
          // `fun x => h x a` decides `fun x => r x a`.
          final r = imported(
            ofRelation(
              h: everyPair(0, 1),
              d: everyPair(1, 2),
              p: lam(app(bvar(5), [bvar(0), bvar(2)])),
              inst: lam(app(bvar(4), [bvar(0), bvar(2)])),
            ),
          );
          expect(r.theorems, isEmpty);
          expect('${r.problems}', contains('where search takes d'));
        });

        test('is refused: the earlier of two whose types differ in form', () {
          // `h : DecidablePred (r y)` for each `y`, and `d` for each pair.
          final h = pi('y', bvar(1), decides(bvar(2), app(bvar(1), [bvar(0)])));
          final r = imported(
            ofRelation(
              h: h,
              d: everyPair(1, 2),
              p: app(bvar(4), [bvar(1)]),
              inst: app(bvar(3), [bvar(1)]),
            ),
          );
          expect(r.theorems, isEmpty);
          expect('${r.problems}', contains('where search takes d'));
        });

        test('but not where the later one decides something else', () {
          // `d` decides `r x x` only, which `r a` is not in general.
          final r = imported(
            ofRelation(
              h: everyPair(0, 1),
              d: pi(
                'x',
                bvar(2),
                app(c('Decidable'), [
                  app(bvar(2), [bvar(0), bvar(0)]),
                ]),
              ),
              p: app(bvar(4), [bvar(1)]),
              inst: app(bvar(3), [bvar(1)]),
            ),
          );
          expect(r.theorems, hasLength(1), reason: '${r.problems}');
        });

        // ∀ (α β : Type) (h : α's equality) (d : β's or α's) (a : α)
        //   (s : Finset α), @Finset.filter α (fun x => x = a)
        //     (fun x => h x a) s = s, as `Finset.image_biUnion` has two.
        for (final (form, equality) in [
          ('DecidableEq', (int of) => app(c('DecidableEq', [one]), [bvar(of)])),
          (
            'a Π',
            (int of) => pi(
              'x',
              bvar(of),
              pi(
                'y',
                bvar(of + 1),
                app(c('Decidable'), [
                  app(c('Eq', [one]), [bvar(of + 2), bvar(1), bvar(0)]),
                ]),
              ),
            ),
          ),
        ]) {
          for (final same in [false, true]) {
            test('equality at ${same ? 'the same type' : 'another type'}, '
                'as $form, ${same ? 'is refused' : 'is not'}', () {
              final r = imported(
                pi(
                  'α',
                  type,
                  pi(
                    'β',
                    type,
                    pi(
                      'h',
                      equality(1),
                      pi(
                        'd',
                        equality(same ? 2 : 1),
                        pi(
                          'a',
                          bvar(3),
                          pi(
                            's',
                            app(c('Finset'), [bvar(4)]),
                            app(c('Eq', [one]), [
                              app(c('Finset'), [bvar(5)]),
                              app(c('Finset.filter'), [
                                bvar(5),
                                lam(
                                  app(c('Eq', [one]), [
                                    bvar(6),
                                    bvar(0),
                                    bvar(2),
                                  ]),
                                ),
                                lam(app(bvar(4), [bvar(0), bvar(2)])),
                                bvar(0),
                              ]),
                              bvar(0),
                            ]),
                          ),
                        ),
                      ),
                    ),
                  ),
                ),
              );
              expect(
                r.theorems,
                hasLength(same ? 0 : 1),
                reason: '${r.problems}',
              );
              if (same) {
                expect('${r.problems}', contains('where search takes d'));
              }
            });
          }
        }

        test('is refused: the earlier of two inside another instance', () {
          // `fun x => instNot (r a x) (h a x)` decides `fun x => ¬r a x`.
          final atX = app(bvar(5), [bvar(2), bvar(0)]);
          final r = imported(
            ofRelation(
              h: everyPair(0, 1),
              d: everyPair(1, 2),
              p: lam(app(c('Not'), [atX])),
              inst: lam(
                app(c('instNot'), [
                  atX,
                  app(bvar(4), [bvar(2), bvar(0)]),
                ]),
              ),
            ),
          );
          expect(r.theorems, isEmpty);
          expect('${r.problems}', contains('where search takes d'));
        });

        test('is refused: one of a constant predicate', () {
          // ∀ (α : Type) (h : DecidablePred fun _ : α => True)
          //   (s : Finset α), @Finset.filter α (fun _ => True) h s = s
          Object always(int alpha) => {
            'k': 'lam',
            'n': 'x',
            'bi': 'default',
            't': bvar(alpha),
            'b': c('True'),
          };
          final r = imported(
            pi(
              'α',
              type,
              pi(
                'h',
                decides(bvar(0), always(0)),
                pi(
                  's',
                  app(c('Finset'), [bvar(1)]),
                  app(c('Eq', [one]), [
                    app(c('Finset'), [bvar(2)]),
                    app(c('Finset.filter'), [
                      bvar(2),
                      always(2),
                      bvar(1),
                      bvar(0),
                    ]),
                    bvar(0),
                  ]),
                ),
              ),
            ),
          );
          expect(r.theorems, isEmpty);
          expect('${r.problems}', contains('of a constant predicate'));
        });
      });

      for (final (lean, symbol, name) in [
        ('Finset.prod', '∏', 'finsetProd'),
        ('Finset.sum', '∑', 'finsetSum'),
      ]) {
        test('`$lean` is `$symbol` at a λ, else by name (0.132.0)', () {
          // ∀ (ι M : Type) [m : X.C M] (s : Finset ι) (f : ι → M),
          //   Finset.prod s (λ i, f i) = Finset.prod s f
          // Before, the second had no spelling that parsed, and one such
          // theorem kept its whole module from importing.
          final finset = constant('Finset', pi('α', type, type));
          final operator = constant(
            lean,
            pi(
              'ι',
              type,
              pi(
                'M',
                type,
                pi(
                  'm',
                  app(c('X.C'), [bvar(0)]),
                  pi(
                    's',
                    app(c('Finset'), [bvar(2)]),
                    pi('f', pi('a', bvar(3), bvar(3)), bvar(3)),
                  ),
                  'instImplicit',
                ),
                'implicit',
              ),
              'implicit',
            ),
          );
          Object at(Object function) =>
              app(c(lean), [bvar(4), bvar(3), bvar(2), bvar(1), function]);
          final r = LeanToIr(
            exportOf(
              'X.t',
              pi(
                'ι',
                type,
                pi(
                  'M',
                  type,
                  pi(
                    'm',
                    app(c('X.C'), [bvar(0)]),
                    pi(
                      's',
                      app(c('Finset'), [bvar(2)]),
                      pi(
                        'f',
                        pi('a', bvar(3), bvar(3)),
                        app(c('Eq', [one]), [
                          bvar(3),
                          at({
                            'k': 'lam',
                            'n': 'i',
                            'bi': 'default',
                            't': bvar(4),
                            'b': app(bvar(1), [bvar(0)]),
                          }),
                          at(bvar(0)),
                        ]),
                      ),
                    ),
                    'instImplicit',
                  ),
                ),
              ),
              [finset, operator, classC],
            ),
            module: 'X',
          ).convert();
          expect(r.theorems, hasLength(1), reason: '${r.problems}');
          final outcome = importAndCheck(r);
          expect(outcome.mismatches, isEmpty, reason: outcome.source);
          expect(outcome.source, contains('($symbol i ∈ s: f(i))'));
          expect(outcome.source, contains('= $name(s, f)'));
        });
      }

      group('`finsetSum` and its instance (0.132.0)', () {
        final constants = [
          constant('Finset', pi('α', type, type)),
          classC,
          // Finset.sum : {ι M : Type} → [X.C M] → Finset ι → (ι → M) → M
          constant(
            'Finset.sum',
            pi(
              'ι',
              type,
              pi(
                'M',
                type,
                pi(
                  'm',
                  app(c('X.C'), [bvar(0)]),
                  pi(
                    's',
                    app(c('Finset'), [bvar(2)]),
                    pi('f', pi('a', bvar(3), bvar(3)), bvar(3)),
                  ),
                  'instImplicit',
                ),
                'implicit',
              ),
              'implicit',
            ),
          ),
          // X.holds : {α : Type} → α → Prop
          constant(
            'X.holds',
            pi('α', type, pi('a', bvar(0), prop), 'implicit'),
          ),
        ];
        ImportedModule imported(Object statement) => LeanToIr(
          exportOf('X.t', statement, constants),
          module: 'X',
        ).convert();

        test('states it where a second one may provide it', () {
          // ∀ (ι M : Type) [m n : X.C M] (s : Finset ι) (f : ι → M),
          //   @Finset.sum ι M m s f = @Finset.sum ι M n s f
          // Read as `finsetSum(s, f) = finsetSum(s, f)`, it said nothing.
          Object at(int instance) => app(c('Finset.sum'), [
            bvar(5),
            bvar(4),
            bvar(instance),
            bvar(1),
            bvar(0),
          ]);
          final r = imported(
            pi(
              'ι',
              type,
              pi(
                'M',
                type,
                pi(
                  'm',
                  app(c('X.C'), [bvar(0)]),
                  pi(
                    'n',
                    app(c('X.C'), [bvar(1)]),
                    pi(
                      's',
                      app(c('Finset'), [bvar(3)]),
                      pi(
                        'f',
                        pi('a', bvar(4), bvar(4)),
                        app(c('Eq', [one]), [bvar(4), at(3), at(2)]),
                      ),
                    ),
                    'instImplicit',
                  ),
                  'instImplicit',
                ),
              ),
            ),
          );
          // Lean's constant states which (since 0.139.0; refused before).
          expect(r.problems, isEmpty);
          final outcome = importAndCheck(r);
          expect(outcome.mismatches, isEmpty, reason: outcome.source);
          expect(
            outcome.source,
            contains('FinsetSum{m}(s, f) = FinsetSum{n}(s, f)'),
          );
        });

        test('short of its function has its type ascribed', () {
          // ∀ (ι M : Type) [m : X.C M] (s : Finset ι),
          //   X.holds (Finset.sum s)
          // `s` tells `ι` alone: bare, what is summed would be unknown.
          final r = imported(
            pi(
              'ι',
              type,
              pi(
                'M',
                type,
                pi(
                  'm',
                  app(c('X.C'), [bvar(0)]),
                  pi(
                    's',
                    app(c('Finset'), [bvar(2)]),
                    app(c('X.holds'), [
                      pi('f', pi('a', bvar(3), bvar(3)), bvar(3)),
                      app(c('Finset.sum'), [
                        bvar(3),
                        bvar(2),
                        bvar(1),
                        bvar(0),
                      ]),
                    ]),
                  ),
                  'instImplicit',
                ),
              ),
            ),
          );
          expect(r.theorems, hasLength(1), reason: '${r.problems}');
          final outcome = importAndCheck(r);
          expect(outcome.mismatches, isEmpty, reason: outcome.source);
          expect(outcome.source, contains('(finsetSum(s): (ι → M) → M)'));
        });
      });

      test('`max` beside an instance of a Prop class is fine', () {
        // ∀ (α : Type) [x : LinearOrder α] [y : X.N α] (a : α),
        //   @Max.max α (…x) a a = a, with `X.N : Type → Prop` (`Nonempty`):
        // a proof provides no operator, so `max` is not ambiguous.
        final propClass = constant('X.N', pi('α', type, prop));
        final r = LeanToIr(
          exportOf(
            'X.t',
            pi(
              'α',
              type,
              pi(
                'x',
                app(c('LinearOrder', [one]), [bvar(0)]),
                pi(
                  'y',
                  app(c('X.N'), [bvar(1)]),
                  pi(
                    'a',
                    bvar(2),
                    app(c('Eq', [one]), [
                      bvar(3),
                      app(c('Max.max'), [
                        bvar(3),
                        app(c('LinearOrder.toMax', [one]), [bvar(3), bvar(2)]),
                        bvar(0),
                        bvar(0),
                      ]),
                      bvar(0),
                    ]),
                  ),
                  'instImplicit',
                ),
                'instImplicit',
              ),
            ),
            [maxClass, maxMax, propClass],
          ),
          module: 'X',
        ).convert();
        expect('${r.problems}', isNot(contains('two instances may provide')));
        expect(r.theorems, hasLength(1), reason: '${r.problems}');
      });

      test('an extern is a class whatever declaration makes it first', () {
        // `X.b : ∀ (α : Type) (x : X.C α), True` comes first, `X.a : ∀ (α
        // : Type) [x : X.C α], True` second: `C` is a class from the
        // start, so `b`'s `x` is an instance entry, as it reads back.
        final r = LeanToIr(
          LeanExport.fromJson({
            'version': 1,
            'module': 'X.Thms',
            'declarations': [
              for (final (name, info) in [
                ('X.b', 'default'),
                ('X.a', 'instImplicit'),
              ])
                {
                  'name': name,
                  'kind': 'theorem',
                  'levelParams': <String>[],
                  'type': pi(
                    'α',
                    type,
                    pi('x', app(c('X.C'), [bvar(0)]), c('True'), info),
                  ),
                },
            ],
            'constants': [classC],
          }),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        for (final t in r.theorems) {
          expect(t.context[1].kind, ContextKind.instance, reason: t.ref.name);
        }
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
      });
    });

    group('0.61.0', () {
      Map<String, Object?> constant(String name, Object type) => {
        'name': name,
        'kind': 'definition',
        'module': 'X.Defs',
        'levelParams': <String>[],
        'type': type,
      };
      LeanExport exportOf(Object type, [List<Object> constants = const []]) =>
          LeanExport.fromJson({
            'version': 1,
            'module': 'X.Thms',
            'declarations': [
              {
                'name': 'X.t',
                'kind': 'theorem',
                'levelParams': <String>[],
                'type': type,
              },
            ],
            'constants': constants,
          });
      Map<String, Object?> eq(Object t, Object a, Object b) =>
          app(c('Eq', [one]), [t, a, b]);
      Map<String, Object?> lam(String n, Object t, Object b) => {
        'k': 'lam',
        'n': n,
        'bi': 'default',
        't': t,
        'b': b,
      };

      test('an application only its type fixes is ascribed (0.63.0)', () {
        // X.coe : {α : Type} → X.E → α (as `DFunLike.coe`'s `α`, which only
        // instance search fixes). ∀ (e : X.E), @X.coe Nat e = @X.coe Nat e
        final coe = app(c('X.coe'), [c('Nat'), bvar(0)]);
        final r = LeanToIr(
          exportOf(pi('e', c('X.E'), eq(c('Nat'), coe, coe)), [
            constant('X.E', type),
            constant(
              'X.coe',
              pi('α', type, pi('e', c('X.E'), bvar(1)), 'implicit'),
            ),
          ]),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('(XCoe(e): ℕ) = (XCoe(e): ℕ)'));
      });

      test('a call applied past its family is ascribed (0.69.0)', () {
        // X.coe : {α : Type} → {β : α → Type} → X.E → (a : α) → β a, as
        // `DFunLike.coe`; at β := fun _ => ℕ → ℕ it takes one more
        // argument: ∀ e m n, @X.coe ℕ (fun _ => ℕ → ℕ) e m n = (same).
        final coe = app(c('X.coe'), [
          c('Nat'),
          lam('_', c('Nat'), pi('x', c('Nat'), c('Nat'))),
          bvar(2),
          bvar(1),
          bvar(0),
        ]);
        final r = LeanToIr(
          exportOf(
            pi(
              'e',
              c('X.E'),
              pi('m', c('Nat'), pi('n', c('Nat'), eq(c('Nat'), coe, coe))),
            ),
            [
              constant('X.E', type),
              constant(
                'X.coe',
                pi(
                  'α',
                  type,
                  pi(
                    'β',
                    pi('a', bvar(0), type),
                    pi(
                      'e',
                      c('X.E'),
                      pi('a', bvar(2), app(bvar(2), [bvar(0)])),
                    ),
                    'implicit',
                  ),
                  'implicit',
                ),
              ),
            ],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('(XCoe(e, m, n): ℕ)'));
      });

      test('an extern at one of two instance binders states it (0.75.0; '
          'refused since 0.63.0)', () {
        // X.toLE : {α : Type} → [self : Preorder α] → X.L α.
        // ∀ (α : Type) [a₁ a₂ : Preorder α], @X.toLE α a₁ = @X.toLE α a₂:
        // as ProofLang without braces, both sides would be `toLE` at the
        // instance found (`Preorder.toLE_injective_iff`'s shape).
        final toLE = constant(
          'X.toLE',
          pi(
            'α',
            type,
            pi(
              'self',
              app(c('Preorder', [one]), [bvar(0)]),
              app(c('X.L'), [bvar(1)]),
              'instImplicit',
            ),
            'implicit',
          ),
        );
        final r = LeanToIr(
          exportOf(
            pi(
              'α',
              type,
              pi(
                'a₁',
                app(c('Preorder', [one]), [bvar(0)]),
                pi(
                  'a₂',
                  app(c('Preorder', [one]), [bvar(1)]),
                  eq(
                    app(c('X.L'), [bvar(2)]),
                    app(c('X.toLE'), [bvar(2), bvar(1)]),
                    app(c('X.toLE'), [bvar(2), bvar(0)]),
                  ),
                  'instImplicit',
                ),
                'instImplicit',
              ),
            ),
            [toLE, constant('X.L', pi('α', type, type))],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('XToLE{a₁} = XToLE{a₂}'));
      });

      // `X.mono : {α : Type} → [Preorder α] → (α → α) → Prop`, used in
      // `∀ (α : Type) [a : AddGroup α] [p : Preorder α] (f : α → α),
      // @X.mono α p f → True`: an `AddGroup` provides no `Preorder`.
      final mono = constant(
        'X.mono',
        pi(
          'α',
          type,
          pi(
            'inst',
            app(c('Preorder', [one]), [bvar(0)]),
            pi('f', pi('a', bvar(1), bvar(2)), prop),
            'instImplicit',
          ),
          'implicit',
        ),
      );
      Map<String, Object?> monoTheorem(String otherClass) => pi(
        'α',
        type,
        pi(
          'a',
          app(c(otherClass, [one]), [bvar(0)]),
          pi(
            'p',
            app(c('Preorder', [one]), [bvar(1)]),
            pi(
              'f',
              pi('x', bvar(2), bvar(3)),
              pi('h', app(c('X.mono'), [bvar(3), bvar(1), bvar(0)]), c('True')),
            ),
            'instImplicit',
          ),
          'instImplicit',
        ),
      );

      test('its instance parameter is at the use\'s universe levels '
          '(0.78.0)', () {
        // X.C.{u} (β : Sort (u+1)) : Type, X.toL.{u} : [self : X.C.{u}
        // (Sort u)] → Nat, used as `@X.toL.{u_1}` in a theorem at `u_1`:
        // the λ's binder is `XC(Sort(u_1))`, not the constant's own `u`.
        Map<String, Object?> param(String n) => {'k': 'param', 'n': n};
        Map<String, Object?> sort(Object l) => {'k': 'sort', 'l': l};
        final r = LeanToIr(
          LeanExport.fromJson({
            'version': 1,
            'module': 'X.Thms',
            'declarations': [
              {
                'name': 'X.t',
                'kind': 'theorem',
                'levelParams': ['u_1'],
                'type': pi(
                  'P',
                  pi(
                    'f',
                    pi(
                      'i',
                      app(c('X.C', [param('u_1')]), [sort(param('u_1'))]),
                      c('Nat'),
                    ),
                    prop,
                  ),
                  app(bvar(0), [
                    c('X.toL', [param('u_1')]),
                  ]),
                ),
              },
            ],
            'constants': [
              {
                'name': 'X.C',
                'kind': 'definition',
                'module': 'X.Defs',
                'levelParams': ['u'],
                'type': pi('β', sort({'k': 'succ', 'l': param('u')}), type),
              },
              {
                'name': 'X.toL',
                'kind': 'definition',
                'module': 'X.Defs',
                'levelParams': ['u'],
                'type': pi(
                  'self',
                  app(c('X.C', [param('u')]), [sort(param('u'))]),
                  c('Nat'),
                  'instImplicit',
                ),
              },
            ],
          }),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('λ i: XC(Sort(u_1)) ↦ XToL{i}'));
      });

      test('an extern used as a function of its instance is a λ over it '
          '(0.78.0)', () {
        // X.toLE : {α : Type} → [self : Preorder α] → X.L α, and
        // ∀ (α : Type) (P : (Preorder α → X.L α) → Prop), P (@X.toLE α):
        // `P(λ i: Preorder(α) ↦ XToLE{i})` (`Preorder.toLE_injective`).
        final toLE = constant(
          'X.toLE',
          pi(
            'α',
            type,
            pi(
              'self',
              app(c('Preorder', [one]), [bvar(0)]),
              app(c('X.L'), [bvar(1)]),
              'instImplicit',
            ),
            'implicit',
          ),
        );
        final r = LeanToIr(
          exportOf(
            pi(
              'α',
              type,
              pi(
                'P',
                pi(
                  'f',
                  pi(
                    'i',
                    app(c('Preorder', [one]), [bvar(0)]),
                    app(c('X.L'), [bvar(1)]),
                  ),
                  prop,
                ),
                app(bvar(0), [
                  app(c('X.toLE'), [bvar(1)]),
                ]),
              ),
            ),
            [toLE, constant('X.L', pi('α', type, type))],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('XToLE{i}'));
      });

      test('an extern beside another family\'s class is fine (0.63.0)', () {
        final r = LeanToIr(
          exportOf(monoTheorem('AddGroup'), [mono]),
          module: 'X',
        ).convert();
        expect('${r.problems}', isNot(contains('two instances')));
        expect(r.theorems, hasLength(1), reason: '${r.problems}');
      });

      test('an extern beside the same family\'s class states it (0.75.0; '
          'refused before)', () {
        // A `LinearOrder` may provide the `Preorder` too.
        final r = LeanToIr(
          exportOf(monoTheorem('LinearOrder'), [mono]),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('XMono{p}(f)'));
      });

      test('two instances of a class with several arguments state theirs '
          '(0.75.0; refused before)', () {
        // X.coe : {F α : Type} → [X.FunLike F α] → F → α.
        // ∀ (F α : Type) [i₁ i₂ : X.FunLike F α] (e : F),
        //   @X.coe F α i₁ e = @X.coe F α i₂ e
        final funLike = constant(
          'X.FunLike',
          pi('F', type, pi('α', type, type)),
        );
        final coe = constant(
          'X.coe',
          pi(
            'F',
            type,
            pi(
              'α',
              type,
              pi(
                'inst',
                app(c('X.FunLike'), [bvar(1), bvar(0)]),
                pi('e', bvar(2), bvar(2)),
                'instImplicit',
              ),
              'implicit',
            ),
            'implicit',
          ),
        );
        final r = LeanToIr(
          exportOf(
            pi(
              'F',
              type,
              pi(
                'α',
                type,
                pi(
                  'i₁',
                  app(c('X.FunLike'), [bvar(1), bvar(0)]),
                  pi(
                    'i₂',
                    app(c('X.FunLike'), [bvar(2), bvar(1)]),
                    pi(
                      'e',
                      bvar(3),
                      eq(
                        bvar(3),
                        app(c('X.coe'), [bvar(4), bvar(3), bvar(2), bvar(0)]),
                        app(c('X.coe'), [bvar(4), bvar(3), bvar(1), bvar(0)]),
                      ),
                    ),
                    'instImplicit',
                  ),
                  'instImplicit',
                ),
              ),
            ),
            [funLike, coe],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('XCoe{i₁}(e) = XCoe{i₂}(e)'));
      });

      test('an instance after an explicit parameter is stated after the '
          'call (0.80.0; refused before)', () {
        // X.D : (α : Type) → [X.C α] → Prop, as `DecidableLE (α) [LE α]`.
        // ∀ (α : Type) [x y : X.C α], X.D α x → X.D α y:
        // `h: XD(α){x}` to `XD(α){y}`.
        final classC = constant('X.C', pi('α', type, type));
        final d = constant(
          'X.D',
          pi(
            'α',
            type,
            pi('inst', app(c('X.C'), [bvar(0)]), prop, 'instImplicit'),
          ),
        );
        final r = LeanToIr(
          exportOf(
            pi(
              'α',
              type,
              pi(
                'x',
                app(c('X.C'), [bvar(0)]),
                pi(
                  'y',
                  app(c('X.C'), [bvar(1)]),
                  pi(
                    'h',
                    app(c('X.D'), [bvar(2), bvar(1)]),
                    app(c('X.D'), [bvar(3), bvar(1)]),
                  ),
                  'instImplicit',
                ),
                'instImplicit',
              ),
            ),
            [classC, d],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('h: XD(α){x}): XD(α){y}'));
      });

      test('only the run of a missed instance is stated (0.80.0)', () {
        // X.f : {α : Type} → [X.C α] → (x : α) → [X.D α] → Prop, and
        // ∀ (α : Type) [c : X.C α] (g : α → X.D α) (x : α), X.f α c x (g x):
        // `g x`, built from the arguments, is stated after the call; `c`,
        // which search finds (no other binder provides one), stays a hole:
        // `XF(x){g(x)}`.
        final classC = constant('X.C', pi('α', type, type));
        final classD = constant('X.D', pi('α', type, type));
        final f = constant(
          'X.f',
          pi(
            'α',
            type,
            pi(
              'c',
              app(c('X.C'), [bvar(0)]),
              pi(
                'x',
                bvar(1),
                pi('d', app(c('X.D'), [bvar(2)]), prop, 'instImplicit'),
              ),
              'instImplicit',
            ),
            'implicit',
          ),
        );
        final r = LeanToIr(
          exportOf(
            pi(
              'α',
              type,
              pi(
                'c',
                app(c('X.C'), [bvar(0)]),
                pi(
                  'g',
                  pi('a', bvar(1), app(c('X.D'), [bvar(2)])),
                  pi(
                    'x',
                    bvar(2),
                    app(c('X.f'), [
                      bvar(3),
                      bvar(2),
                      bvar(0),
                      app(bvar(1), [bvar(0)]),
                    ]),
                  ),
                ),
                'instImplicit',
              ),
            ),
            [classC, classD, f],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('XF(x){g(x)}'));
      });

      test('an instance of a Prop class is never refused', () {
        // X.pick : {α : Type} → [X.N α] → α → α, `X.N : Type → Prop`
        // (`Nonempty`). ∀ (α : Type) [n₁ n₂ : X.N α] (a : α),
        //   @X.pick α n₁ a = @X.pick α n₂ a: proofs, so the same.
        final propClass = constant('X.N', pi('α', type, prop));
        final pick = constant(
          'X.pick',
          pi(
            'α',
            type,
            pi(
              'inst',
              app(c('X.N'), [bvar(0)]),
              pi('a', bvar(1), bvar(2)),
              'instImplicit',
            ),
            'implicit',
          ),
        );
        final r = LeanToIr(
          exportOf(
            pi(
              'α',
              type,
              pi(
                'n₁',
                app(c('X.N'), [bvar(0)]),
                pi(
                  'n₂',
                  app(c('X.N'), [bvar(1)]),
                  pi(
                    'a',
                    bvar(2),
                    eq(
                      bvar(3),
                      app(c('X.pick'), [bvar(3), bvar(2), bvar(0)]),
                      app(c('X.pick'), [bvar(3), bvar(1), bvar(0)]),
                    ),
                  ),
                  'instImplicit',
                ),
                'instImplicit',
              ),
            ),
            [propClass, pick],
          ),
          module: 'X',
        ).convert();
        expect('${r.problems}', isNot(contains('two instances')));
        expect(r.theorems, hasLength(1), reason: '${r.problems}');
      });

      test('a set builder prints, and checks', () {
        // ∀ (α : Type) (p : α → Prop), Set.ofPred α (λ x, p x) = same
        final setOf = app(c('Set.ofPred', [one]), [
          bvar(1),
          lam('x', bvar(1), app(bvar(1), [bvar(0)])),
        ]);
        final r = LeanToIr(
          exportOf(
            pi(
              'α',
              type,
              pi(
                'p',
                pi('a', bvar(0), prop),
                eq(app(c('Set', [one]), [bvar(1)]), setOf, setOf),
              ),
            ),
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('{x: α | p(x)}'));
      });

      test('a predicate that is no λ is η-expanded (0.71.0)', () {
        // ∀ (α : Type) (p : α → Prop), Set.ofPred α p = Set.ofPred α p ∧
        //   (Exists α p → Exists α p)
        final setOf = app(c('Set.ofPred', [one]), [bvar(1), bvar(0)]);
        final exists = app(c('Exists', [one]), [bvar(1), bvar(0)]);
        // The same, under `h`.
        final existsUnderH = app(c('Exists', [one]), [bvar(2), bvar(1)]);
        final r = LeanToIr(
          exportOf(
            pi(
              'α',
              type,
              pi(
                'p',
                pi('a', bvar(0), prop),
                app(c('And'), [
                  eq(app(c('Set', [one]), [bvar(1)]), setOf, setOf),
                  pi('h', exists, existsUnderH),
                ]),
              ),
            ),
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('{x: α | p(x)}'));
        expect(outcome.source, contains('∃ x: α: p(x)'));
      });

      test('a predicate converting to a λ is applied by substitution', () {
        // ∀ (α : Type) (a : α), Exists α (Eq α a) → True: `Eq α a`
        // η-expands to `λ y ↦ a = y`; the body is `a = x`, no redex.
        final r = LeanToIr(
          exportOf(
            pi(
              'α',
              type,
              pi(
                'a',
                bvar(0),
                pi(
                  'h',
                  app(c('Exists', [one]), [
                    bvar(1),
                    app(c('Eq', [one]), [bvar(1), bvar(0)]),
                  ]),
                  c('True'),
                ),
              ),
            ),
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('∃ x: α: a = x'));
      });

      test('a set builder applied to its type alone is a λ (0.71.0)', () {
        // X.inj : {A B : Type} → (A → B) → Prop.
        // ∀ (α : Type), X.inj (@Set.ofPred α) → True
        final inj = constant(
          'X.inj',
          pi(
            'A',
            type,
            pi('B', type, pi('f', pi('a', bvar(1), bvar(1)), prop), 'implicit'),
            'implicit',
          ),
        );
        final r = LeanToIr(
          exportOf(
            pi(
              'α',
              type,
              pi(
                'h',
                app(c('X.inj'), [
                  pi('a', bvar(0), prop),
                  app(c('Set', [one]), [bvar(0)]),
                  app(c('Set.ofPred', [one]), [bvar(0)]),
                ]),
                c('True'),
              ),
            ),
            [inj],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('↦ {x: α | p(x)}'));
      });

      test('an instance premise stays an instance binder (0.71.0)', () {
        // ∀ (α : Type) [X.N α] (a : α), X.pick α inst a = a, X.N a class
        // of propositions (`Nonempty`) and the binder anonymous: as `X.N α →
        // …`, X.pick would find no instance in Lean.
        final propClass = constant('X.N', pi('α', type, prop));
        final pick = constant(
          'X.pick',
          pi(
            'α',
            type,
            pi(
              'inst',
              app(c('X.N'), [bvar(0)]),
              pi('a', bvar(1), bvar(2)),
              'instImplicit',
            ),
            'implicit',
          ),
        );
        final r = LeanToIr(
          exportOf(
            pi(
              'α',
              type,
              pi(
                'inst._@.X._hyg.1',
                app(c('X.N'), [bvar(0)]),
                pi(
                  'a',
                  bvar(1),
                  eq(
                    bvar(2),
                    app(c('X.pick'), [bvar(2), bvar(1), bvar(0)]),
                    bvar(0),
                  ),
                ),
                'instImplicit',
              ),
            ),
            [propClass, pick],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final statement = r.theorems.single.statement;
        expect(
          statement,
          isA<IrQuant>().having(
            (q) => q.binder.info,
            'info',
            BinderInfo.instance,
          ),
        );
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
      });

      test('a Prop class instance built from the arguments is stated '
          '(0.75.0; refused before)', () {
        // As `apply_invFun_apply`'s `@invFun _ _ ⟨a⟩`: search builds no
        // `X.N α` from `a`. ∀ (α : Type) (a : α), X.pick α (X.N.mk a) a = a
        final propClass = constant('X.N', pi('α', type, prop));
        final mk = constant(
          'X.N.mk',
          pi('α', type, pi('a', bvar(0), app(c('X.N'), [bvar(1)])), 'implicit'),
        );
        final pick = constant(
          'X.pick',
          pi(
            'α',
            type,
            pi(
              'inst',
              app(c('X.N'), [bvar(0)]),
              pi('a', bvar(1), bvar(2)),
              'instImplicit',
            ),
            'implicit',
          ),
        );
        final r = LeanToIr(
          exportOf(
            pi(
              'α',
              type,
              pi(
                'a',
                bvar(0),
                eq(
                  bvar(1),
                  app(c('X.pick'), [
                    bvar(1),
                    app(c('X.N.mk'), [bvar(1), bvar(0)]),
                    bvar(0),
                  ]),
                  bvar(0),
                ),
              ),
            ),
            [propClass, mk, pick],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('XPick{XNMk(a)}(a) = a'));
      });

      test('a pair type is `×`, its projections `p.1` and `p.2`', () {
        // ∀ (p : Prod Nat Nat), Prod.fst p = Prod.snd p → True
        final prodNat = app(c('Prod', [one, one]), [c('Nat'), c('Nat')]);
        Map<String, Object?> proj(String n) =>
            app(c(n, [one, one]), [c('Nat'), c('Nat'), bvar(0)]);
        final projType = pi(
          'α',
          type,
          pi(
            'β',
            type,
            pi('p', app(c('Prod', [one, one]), [bvar(1), bvar(0)]), bvar(2)),
            'implicit',
          ),
          'implicit',
        );
        final r = LeanToIr(
          exportOf(
            pi(
              'p',
              prodNat,
              pi(
                'h',
                eq(c('Nat'), proj('Prod.fst'), proj('Prod.snd')),
                c('True'),
              ),
            ),
            [constant('Prod.fst', projType), constant('Prod.snd', projType)],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final outcome = importAndCheck(r);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('p: ℕ × ℕ'));
        expect(outcome.source, contains('p.1 = p.2'));
      });

      test('`outParam T` is `T`', () {
        final ir = LeanToIr(exportOf(c('True')), module: 'X');
        expect(
          ir.termOf(app(c('outParam', [one]), [c('Nat')])),
          isA<IrConst>(),
        );
      });

      test('a name Lean source cannot write has no spelling (0.64.0)', () {
        // ∀ (n : _private.X.0.P), True: a private constant's numeric part.
        // Refused, as before quoted names (they quote only names Lean
        // writes: `Bool.true`).
        final r = LeanToIr(
          exportOf(pi('n', c('_private.X.0.P'), c('True')), [
            constant('_private.X.0.P', type),
          ]),
          module: 'X',
        ).convert();
        expect(r.theorems, isEmpty);
        expect('${r.problems}', contains('has no ProofLang spelling'));
        // A keyword part is quoted instead.
        final ok = LeanToIr(
          exportOf(pi('b', c('Bool'), eq(c('Bool'), bvar(0), c('Bool.true'))), [
            constant('Bool', type),
            constant('Bool.true', c('Bool')),
          ]),
          module: 'X',
        ).convert();
        expect(ok.problems, isEmpty);
        final outcome = importAndCheck(ok);
        expect(outcome.mismatches, isEmpty, reason: outcome.source);
        expect(outcome.source, contains('= "Bool.true"'));
      });

      test('`autoParam T tac` and `optParam T d` are `T` (0.64.0)', () {
        final ir = LeanToIr(exportOf(c('True')), module: 'X');
        expect(
          ir.termOf(app(c('autoParam', [one]), [c('Nat'), c('X.tac')])),
          isA<IrConst>(),
        );
        expect(
          ir.termOf(
            app(c('optParam', [one]), [
              c('Nat'),
              {'k': 'nat', 'v': '0'},
            ]),
          ),
          isA<IrConst>(),
        );
      });

      test('`imax` levels that reduce', () {
        final ir = LeanToIr(exportOf(c('True')), module: 'X');
        Map<String, Object?> level(String k, [Object? a, Object? b]) => {
          'k': k,
          'a': ?a,
          'b': ?b,
        };
        final u = {'k': 'param', 'n': 'u'};
        final v = {'k': 'param', 'n': 'v'};
        final succV = {'k': 'succ', 'l': v};
        IrLevel sortOf(Object l) =>
            (ir.termOf({'k': 'sort', 'l': l}) as IrSort).level;
        // imax u (v + 1) = max u (v + 1): never zero.
        expect(
          sortOf(level('imax', u, succV)),
          IrLevel.max(LevelParam('u'), LevelParam('v').succ()),
        );
        // imax 0 v = v; imax u u = u; imax u 0 = 0.
        expect(sortOf(level('imax', {'k': 'zero'}, v)), LevelParam('v'));
        expect(sortOf(level('imax', u, u)), LevelParam('u'));
        expect(sortOf(level('imax', u, {'k': 'zero'})), IrLevel.zero);
        // imax u v stays refused.
        expect(() => sortOf(level('imax', u, v)), throwsA(anything));
      });

      test('a dependent is reported as depending on the dropped one', () {
        // ∀ (n : X.E), True: dropping the extern `E` drops the theorem,
        // reported with its own cause.
        final r = LeanToIr(
          exportOf(pi('n', c('X.E'), c('True')), [constant('X.E', type)]),
          module: 'X',
        ).convert();
        final e = r.externs.single.ref.name;
        final reduced = r.without({e}, 'some reason');
        expect(reduced.theorems, isEmpty);
        final byName = {
          for (final p in reduced.problems) p.declaration: p.message,
        };
        // An extern has no Lean origin recorded: its ProofLang name.
        expect(byName[e], 'some reason');
        expect(byName['X.t'], 'it depends on $e, which was not imported');
      });

      test('`Prod` not fully applied stays an extern', () {
        // ∀ (f : (Type → Type) → Prop), f (Prod Nat) → True
        final r = LeanToIr(
          exportOf(
            pi(
              'f',
              pi('g', pi('a', type, type), prop),
              pi(
                'h',
                app(bvar(0), [
                  app(c('Prod', [one, one]), [c('Nat')]),
                ]),
                c('True'),
              ),
            ),
            [constant('Prod', pi('α', type, pi('β', type, type)))],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        expect(r.externs.map((e) => e.leanName), contains('Prod'));
      });

      test('a declaration longer than the limit is dropped (0.152.0)', () {
        // ∀ long: ℕ, long = long, its variable named past the limit.
        final long = 'n' * ImportPrinter.maxDeclarationLength;
        final r = LeanToIr(
          exportOf(
            pi(
              long,
              c('Nat'),
              app(c('Eq', [one]), [c('Nat'), bvar(0), bvar(0)]),
            ),
          ),
          module: 'X',
        ).convert();
        final name = r.theorems.single.ref.name;
        expect(const ImportPrinter().unprintable(r), {
          name: contains('it would take over 1000000 characters'),
        });
        final outcome = checkDroppingMismatches(r, importAndCheck, bulk: true);
        expect(outcome.imported.theorems, isEmpty);
      });

      test('a premise that hides an instance after an implicit argument is '
          'cited as `@h` (0.152.0)', () {
        // ∀ (hN : ∀ {α : Type} [X.N α], True) (hT : ∀ {α : Type}, True), True:
        // at `hN` alone Lean would introduce both, and `hN` still take one.
        final r = LeanToIr(
          exportOf(
            pi(
              'hN',
              pi(
                'α',
                type,
                pi('inst', app(c('X.N'), [bvar(0)]), c('True'), 'instImplicit'),
                'implicit',
              ),
              pi('hT', pi('α', type, c('True'), 'implicit'), c('True')),
            ),
            [constant('X.N', pi('α', type, prop))],
          ),
          module: 'X',
        ).convert();
        expect(r.problems, isEmpty);
        final proof = r.theorems.single.proof! as IrTacticProof;
        expect(proof.text, endsWith(' @hN hT'));
      });

      test('an unprintable declaration is dropped on its own', () {
        // Two theorems; one is made unprintable by an IR node the printer
        // has no spelling for, as a bulk import meets it.
        final r = LeanToIr(
          LeanExport.fromJson({
            'version': 1,
            'module': 'X.Thms',
            'declarations': [
              for (final n in ['X.good', 'X.bad'])
                {
                  'name': n,
                  'kind': 'theorem',
                  'levelParams': <String>[],
                  'type': c('True'),
                },
            ],
            'constants': <Object>[],
          }),
          module: 'X',
        ).convert();
        // A metavariable: never printed (the elaborator's own).
        final broken = ImportedModule(
          module: r.module,
          externs: r.externs,
          theorems: [
            for (final t in r.theorems)
              t.ref.name == 'bad'
                  ? IrTheorem(
                      t.ref,
                      context: t.context,
                      statement: const IrMVar(0),
                      proof: t.proof,
                    )
                  : t,
          ],
          hashes: r.hashes,
          problems: r.problems,
          origins: r.origins,
          leanImports: r.leanImports,
        );
        expect(const ImportPrinter().unprintable(broken).keys, ['bad']);
        final outcome = checkDroppingMismatches(
          broken,
          importAndCheck,
          bulk: true,
        );
        expect(outcome.imported.theorems.map((t) => t.ref.name), ['good']);
        expect(
          '${outcome.imported.problems}',
          contains('no ProofLang spelling'),
        );
      });
    });
  });

  group('instance projections unfold (0.72.0)', () {
    // `EquivLike.toEquiv`'s shape, small: classes `C α` (field `get : α →
    // α`) and `D α` (field `dget`), and the instance `D.toC : [D α] → C α
    // := ⟨D.dget⟩`. `C.get` at `D.toC x` is `D.dget` at `x`, as Lean's
    // `whnf` makes it.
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
    const type = {
      'k': 'sort',
      'l': {
        'k': 'succ',
        'l': {'k': 'zero'},
      },
    };
    Map<String, Object?> constant(
      String name,
      Object type, {
      Object? value,
      bool instance = false,
    }) => {
      'name': name,
      'kind': value == null ? 'inductive' : 'definition',
      'module': 'X.Defs',
      'levelParams': <String>[],
      'type': type,
      'value': ?value,
      if (instance) 'instanceReducible': true,
    };
    // `{α : Type} → [self : K α] → α → α := fun α self => self.1`.
    Map<String, Object?> projection(String name, String structure) => constant(
      name,
      pi(
        'α',
        type,
        pi(
          'self',
          app(c(structure), [bvar(0)]),
          pi('a', bvar(1), bvar(2)),
          'instImplicit',
        ),
        'implicit',
      ),
      value: lam(
        'α',
        type,
        lam('self', app(c(structure), [bvar(0)]), {
          'k': 'proj',
          's': structure,
          'i': 0,
          'e': bvar(0),
        }),
      ),
    );
    final constants = [
      constant('X.C', pi('α', type, type)),
      constant('X.D', pi('α', type, type)),
      projection('X.C.get', 'X.C'),
      projection('X.D.dget', 'X.D'),
      // `D.toC : {α} → [inst : D α] → C α := fun α inst => ⟨D.dget⟩`.
      constant(
        'X.D.toC',
        pi(
          'α',
          type,
          pi(
            'inst',
            app(c('X.D'), [bvar(0)]),
            app(c('X.C'), [bvar(1)]),
            'instImplicit',
          ),
          'implicit',
        ),
        value: lam(
          'α',
          type,
          lam(
            'inst',
            app(c('X.D'), [bvar(0)]),
            app(c('X.C.mk'), [
              bvar(1),
              app(c('X.D.dget'), [bvar(1), bvar(0)]),
            ]),
          ),
        ),
        instance: true,
      ),
    ];
    LeanExport export(Object theoremType, [List<Object> more = const []]) =>
        LeanExport.fromJson({
          'version': 1,
          'module': 'X.Thms',
          'declarations': [
            {
              'name': 'X.t',
              'kind': 'theorem',
              'levelParams': <String>[],
              'type': theoremType,
            },
          ],
          'constants': [...constants, ...more],
        });
    // `C.get α inst a = a`, under `α`, `x`, `a` (bvars 2, 1, 0).
    Map<String, Object?> getEq(Object inst) => app(c('Eq'), [
      bvar(2),
      app(c('X.C.get'), [bvar(2), inst, bvar(0)]),
      bvar(0),
    ]);
    Set<String> externsOf(ImportedModule r) => {
      for (final e in r.externs) e.leanName,
    };

    test('at an instance derived from a local one, to its projection', () {
      // ∀ (α : Type) [x : D α] (a : α), C.get (D.toC x) a = a
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'x',
              app(c('X.D'), [bvar(0)]),
              pi('a', bvar(1), getEq(app(c('X.D.toC'), [bvar(2), bvar(1)]))),
              'instImplicit',
            ),
          ),
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      expect(externsOf(r), contains('X.D.dget'));
      expect(externsOf(r), isNot(contains('X.C.get')));
    });

    test('not at a concrete instance', () {
      // `instC : C α := fun α => ⟨fun a => a⟩`, a global instance: `C.get`
      // stays (Mathlib states `⇑e`, not `e.toFun`).
      // ∀ (α : Type) (a : α), C.get instC a = a
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'a',
              bvar(0),
              app(c('Eq'), [
                bvar(1),
                app(c('X.C.get'), [
                  bvar(1),
                  app(c('X.instC'), [bvar(1)]),
                  bvar(0),
                ]),
                bvar(0),
              ]),
            ),
          ),
          [
            constant(
              'X.instC',
              pi('α', type, app(c('X.C'), [bvar(0)]), 'implicit'),
              value: lam(
                'α',
                type,
                app(c('X.C.mk'), [bvar(0), lam('a', bvar(0), bvar(0))]),
              ),
              instance: true,
            ),
          ],
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      expect(externsOf(r), contains('X.C.get'));
    });

    test('not across a type synonym', () {
      // `toSyn : {α} → [D α] → C (Syn α) := fun α inst => ⟨D.dget⟩`, as
      // `OrderDual`'s `Min` from a `Max α` (`toDual_sup`): `C.get` at `Syn
      // α` would become `D.dget` at `α`, on another carrier.
      final syn = app(c('X.Syn'), [bvar(2)]);
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'x',
              app(c('X.D'), [bvar(0)]),
              pi(
                'a',
                bvar(1),
                app(c('Eq'), [
                  syn,
                  app(c('X.C.get'), [
                    syn,
                    app(c('X.toSyn'), [bvar(2), bvar(1)]),
                    bvar(0),
                  ]),
                  bvar(0),
                ]),
              ),
              'instImplicit',
            ),
          ),
          [
            constant(
              'X.Syn',
              pi('α', type, type),
              value: lam('α', type, bvar(0)),
            ),
            constant(
              'X.toSyn',
              pi(
                'α',
                type,
                pi(
                  'inst',
                  app(c('X.D'), [bvar(0)]),
                  app(c('X.C'), [
                    app(c('X.Syn'), [bvar(1)]),
                  ]),
                  'instImplicit',
                ),
                'implicit',
              ),
              value: lam(
                'α',
                type,
                lam(
                  'inst',
                  app(c('X.D'), [bvar(0)]),
                  app(c('X.C.mk'), [
                    app(c('X.Syn'), [bvar(1)]),
                    app(c('X.D.dget'), [bvar(1), bvar(0)]),
                  ]),
                ),
              ),
              instance: true,
            ),
          ],
        ),
        module: 'X',
      ).convert();
      expect(externsOf(r), contains('X.C.get'));
      expect(externsOf(r), isNot(contains('X.D.dget')));
    });

    test('not across a type synonym in a later class argument', () {
      // `toSyn2 : {M α} → [D2 M α] → C2 M (Syn α) := ⟨D2.dget⟩`, as `SMul
      // M αᵒᵈ` from `SMul M α`: `M` agrees, `Syn α` is not `α`.
      Map<String, Object?> cls2(String n) =>
          constant(n, pi('M', type, pi('α', type, type)));
      // `{M α : Type} → [self : K M α] → α → α := fun M α self => self.1`.
      Map<String, Object?> proj2(String name, String structure) => constant(
        name,
        pi(
          'M',
          type,
          pi(
            'α',
            type,
            pi(
              'self',
              app(c(structure), [bvar(1), bvar(0)]),
              pi('a', bvar(1), bvar(2)),
              'instImplicit',
            ),
            'implicit',
          ),
          'implicit',
        ),
        value: lam(
          'M',
          type,
          lam(
            'α',
            type,
            lam('self', app(c(structure), [bvar(1), bvar(0)]), {
              'k': 'proj',
              's': structure,
              'i': 0,
              'e': bvar(0),
            }),
          ),
        ),
      );
      // Under M, α, x, a (bvars 3, 2, 1, 0).
      final syn = app(c('X.Syn'), [bvar(2)]);
      final r = LeanToIr(
        export(
          pi(
            'M',
            type,
            pi(
              'α',
              type,
              pi(
                'x',
                app(c('X.D2'), [bvar(1), bvar(0)]),
                pi(
                  'a',
                  bvar(1),
                  app(c('Eq'), [
                    syn,
                    app(c('X.C2.get'), [
                      bvar(3),
                      syn,
                      app(c('X.toSyn2'), [bvar(3), bvar(2), bvar(1)]),
                      bvar(0),
                    ]),
                    bvar(0),
                  ]),
                ),
                'instImplicit',
              ),
            ),
          ),
          [
            cls2('X.C2'),
            cls2('X.D2'),
            proj2('X.C2.get', 'X.C2'),
            proj2('X.D2.dget', 'X.D2'),
            constant(
              'X.Syn',
              pi('α', type, type),
              value: lam('α', type, bvar(0)),
            ),
            constant(
              'X.toSyn2',
              pi(
                'M',
                type,
                pi(
                  'α',
                  type,
                  pi(
                    'inst',
                    app(c('X.D2'), [bvar(1), bvar(0)]),
                    app(c('X.C2'), [
                      bvar(2),
                      app(c('X.Syn'), [bvar(1)]),
                    ]),
                    'instImplicit',
                  ),
                  'implicit',
                ),
                'implicit',
              ),
              value: lam(
                'M',
                type,
                lam(
                  'α',
                  type,
                  lam(
                    'inst',
                    app(c('X.D2'), [bvar(1), bvar(0)]),
                    app(c('X.C2.mk'), [
                      bvar(2),
                      app(c('X.Syn'), [bvar(1)]),
                      app(c('X.D2.dget'), [bvar(2), bvar(1), bvar(0)]),
                    ]),
                  ),
                ),
              ),
              instance: true,
            ),
          ],
        ),
        module: 'X',
      ).convert();
      expect(externsOf(r), contains('X.C2.get'));
      expect(externsOf(r), isNot(contains('X.D2.dget')));
    });

    test('at the use\'s universe levels, or not at all', () {
      // `D.toC.{w}`'s field uses `D.dget.{w}`: the value is instantiated
      // at the use's levels (`D.toC.{v}`, [leanSubstLevels]); a use with
      // another number of levels than the definition's is not unfolded.
      const w = {'k': 'param', 'n': 'w'};
      final leaky = [
        for (final k in constants)
          if ((k as Map)['name'] == 'X.D.toC')
            {
              ...k,
              'levelParams': ['w'],
              'value': lam(
                'α',
                type,
                lam(
                  'inst',
                  app(c('X.D'), [bvar(0)]),
                  app(c('X.C.mk'), [
                    bvar(1),
                    app(
                      {
                        'k': 'const',
                        'n': 'X.D.dget',
                        'ls': [w],
                      },
                      [bvar(1), bvar(0)],
                    ),
                  ]),
                ),
              ),
            }
          else
            k,
      ];
      ImportedModule at(List<Object> levels) => LeanToIr(
        LeanExport.fromJson({
          'version': 1,
          'module': 'X.Thms',
          'declarations': [
            {
              'name': 'X.t',
              'kind': 'theorem',
              'levelParams': ['v'],
              'type': pi(
                'α',
                type,
                pi(
                  'x',
                  app(c('X.D'), [bvar(0)]),
                  pi(
                    'a',
                    bvar(1),
                    getEq(
                      app(
                        {'k': 'const', 'n': 'X.D.toC', 'ls': levels},
                        [bvar(2), bvar(1)],
                      ),
                    ),
                  ),
                  'instImplicit',
                ),
              ),
            },
          ],
          'constants': leaky,
        }),
        module: 'X',
      ).convert();
      final atV = at([
        {'k': 'param', 'n': 'v'},
      ]);
      expect(externsOf(atV), contains('X.D.dget'));
      expect(externsOf(atV), isNot(contains('X.C.get')));
      final mismatched = at([]);
      expect(externsOf(mismatched), contains('X.C.get'));
      expect(externsOf(mismatched), isNot(contains('X.D.dget')));
    });

    test('not at an instance built from the arguments', () {
      // `ofVal : {α} → [D α] → (v : α) → C α := fun α inst v => ⟨D.dget⟩`
      // at the theorem's `a` (`Equiv.ord_def`'s shape): search finds no such
      // instance, so it is not unfolded away; since 0.75.0 it is stated
      // (refused before).
      final r = LeanToIr(
        export(
          pi(
            'α',
            type,
            pi(
              'x',
              app(c('X.D'), [bvar(0)]),
              pi(
                'a',
                bvar(1),
                getEq(app(c('X.ofVal'), [bvar(2), bvar(1), bvar(0)])),
              ),
              'instImplicit',
            ),
          ),
          [
            constant(
              'X.ofVal',
              pi(
                'α',
                type,
                pi(
                  'inst',
                  app(c('X.D'), [bvar(0)]),
                  pi('v', bvar(1), app(c('X.C'), [bvar(2)])),
                  'instImplicit',
                ),
                'implicit',
              ),
              value: lam(
                'α',
                type,
                lam(
                  'inst',
                  app(c('X.D'), [bvar(0)]),
                  lam(
                    'v',
                    bvar(1),
                    app(c('X.C.mk'), [
                      bvar(2),
                      app(c('X.D.dget'), [bvar(2), bvar(1)]),
                    ]),
                  ),
                ),
              ),
              instance: true,
            ),
          ],
        ),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      expect(r.externs.map((e) => e.leanName), contains('X.C.get'));
      expect(r.externs.map((e) => e.leanName), isNot(contains('X.D.dget')));
      final outcome = importAndCheck(r);
      expect(outcome.mismatches, isEmpty, reason: outcome.source);
      expect(outcome.source, contains('XCGet{XOfVal(a)}'));
    });

    test('not at an instance that is no instance or reducible', () {
      // `D.toC` as a plain definition: Lean's instance transparency does
      // not unfold it, so neither does the import.
      final plain = [
        for (final k in constants)
          if ((k as Map)['name'] == 'X.D.toC')
            {...k}..remove('instanceReducible')
          else
            k,
      ];
      final r = LeanToIr(
        LeanExport.fromJson({
          'version': 1,
          'module': 'X.Thms',
          'declarations': [
            {
              'name': 'X.t',
              'kind': 'theorem',
              'levelParams': <String>[],
              'type': pi(
                'α',
                type,
                pi(
                  'x',
                  app(c('X.D'), [bvar(0)]),
                  pi(
                    'a',
                    bvar(1),
                    getEq(app(c('X.D.toC'), [bvar(2), bvar(1)])),
                  ),
                  'instImplicit',
                ),
              ),
            },
          ],
          'constants': plain,
        }),
        module: 'X',
      ).convert();
      expect(externsOf(r), contains('X.C.get'));
      expect(externsOf(r), isNot(contains('X.D.dget')));
    });
  });

  group('unfoldings through abbreviations (0.73.0)', () {
    Map<String, Object?> c(String n) => {'k': 'const', 'n': n, 'ls': []};
    Map<String, Object?> app(Object f, List<Object> args) {
      var e = f;
      for (final a in args) {
        e = {'k': 'app', 'f': e, 'a': a};
      }
      return e as Map<String, Object?>;
    }

    Map<String, Object?> bvar(int i) => {'k': 'bvar', 'i': i};
    Map<String, Object?> pi(String n, Object t, Object b) => {
      'k': 'pi',
      'n': n,
      'bi': 'default',
      't': t,
      'b': b,
    };
    Map<String, Object?> lam(String n, Object t, Object b) => {
      'k': 'lam',
      'n': n,
      'bi': 'default',
      't': t,
      'b': b,
    };
    const type = {
      'k': 'sort',
      'l': {
        'k': 'succ',
        'l': {'k': 'zero'},
      },
    };
    Map<String, Object?> constant(
      String name,
      String kind,
      Object type, {
      Object? value,
    }) => {
      'name': name,
      'kind': kind,
      'module': 'X.Defs',
      'levelParams': <String>[],
      'type': type,
      'value': ?value,
      if (value != null) 'reducible': true,
    };

    test('an abbreviation an unfolding meets is inlined', () {
      // `Outer α := Inner α`, `Inner α := α → Box α` (abbrevs), `Box` an
      // inductive. A theorem about `Outer`: its extern unfolds to `α → Box
      // α`, with `Inner` inlined (no extern) and `Box` added.
      final r = LeanToIr(
        LeanExport.fromJson({
          'version': 1,
          'module': 'X.Thms',
          'declarations': [
            {
              'name': 'X.t',
              'kind': 'theorem',
              'levelParams': <String>[],
              'type': pi(
                'α',
                type,
                pi(
                  'h',
                  app(c('X.Outer'), [bvar(0)]),
                  app(c('X.Outer'), [bvar(1)]),
                ),
              ),
            },
          ],
          'constants': [
            constant('X.Box', 'inductive', pi('α', type, type)),
            constant(
              'X.Inner',
              'definition',
              pi('α', type, type),
              value: lam(
                'α',
                type,
                pi('_', bvar(0), app(c('X.Box'), [bvar(1)])),
              ),
            ),
            constant(
              'X.Outer',
              'definition',
              pi('α', type, type),
              value: lam('α', type, app(c('X.Inner'), [bvar(0)])),
            ),
          ],
        }),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final names = {for (final e in r.externs) e.leanName};
      expect(names, containsAll(['X.Outer', 'X.Box']));
      expect(names, isNot(contains('X.Inner')));
      final outer = r.externs.firstWhere((e) => e.leanName == 'X.Outer');
      expect(outer.value, isA<IrPi>());
    });

    test('an unfolding not given adds no extern', () {
      // `Outer α := α → Pair (Box α) (Foo α)`, with `Foo` a definition
      // (not reducible) the import has nowhere else: `Pair` and `Box` are
      // added while converting, then `Foo` refuses the unfolding, and they
      // go with it.
      final r = LeanToIr(
        LeanExport.fromJson({
          'version': 1,
          'module': 'X.Thms',
          'declarations': [
            {
              'name': 'X.t',
              'kind': 'theorem',
              'levelParams': <String>[],
              'type': pi(
                'α',
                type,
                pi(
                  'h',
                  app(c('X.Outer'), [bvar(0)]),
                  app(c('X.Outer'), [bvar(1)]),
                ),
              ),
            },
          ],
          'constants': [
            constant('X.Box', 'inductive', pi('α', type, type)),
            constant('X.Pair', 'inductive', pi('a', type, pi('b', type, type))),
            {
              'name': 'X.Foo',
              'kind': 'definition',
              'module': 'X.Defs',
              'levelParams': <String>[],
              'type': pi('α', type, type),
              'value': lam('α', type, bvar(0)),
            },
            constant(
              'X.Outer',
              'definition',
              pi('α', type, type),
              value: lam(
                'α',
                type,
                pi(
                  '_',
                  bvar(0),
                  app(c('X.Pair'), [
                    app(c('X.Box'), [bvar(1)]),
                    app(c('X.Foo'), [bvar(1)]),
                  ]),
                ),
              ),
            ),
          ],
        }),
        module: 'X',
      ).convert();
      expect(r.problems, isEmpty);
      final names = {for (final e in r.externs) e.leanName};
      expect(names, contains('X.Outer'));
      expect(names, isNot(contains('X.Box')));
      expect(names, isNot(contains('X.Pair')));
      final outer = r.externs.firstWhere((e) => e.leanName == 'X.Outer');
      expect(outer.value, isNull);
    });
  });

  test('an unapplied Prod.fst is λ p ↦ p.1 (0.74.0)', () {
    // ∀ (α β : Type), @Prod.fst α β = @Prod.fst α β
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
    const type = {
      'k': 'sort',
      'l': {
        'k': 'succ',
        'l': {'k': 'zero'},
      },
    };
    final fst = app(c('Prod.fst'), [bvar(1), bvar(0)]);
    final r = LeanToIr(
      LeanExport.fromJson({
        'version': 1,
        'module': 'X.Thms',
        'declarations': [
          {
            'name': 'X.t',
            'kind': 'theorem',
            'levelParams': <String>[],
            'type': pi(
              'α',
              type,
              pi(
                'β',
                type,
                app(c('Eq'), [
                  pi('_', app(c('Prod'), [bvar(1), bvar(0)]), bvar(2)),
                  fst,
                  fst,
                ]),
              ),
            ),
          },
        ],
        'constants': [
          {
            'name': 'Prod',
            'kind': 'inductive',
            'module': 'Init.Prelude',
            'levelParams': <String>[],
            'type': pi('α', type, pi('β', type, type)),
          },
          {
            'name': 'Prod.fst',
            'kind': 'definition',
            'module': 'Init.Prelude',
            'levelParams': <String>[],
            // {α β : Type} → (self : Prod α β) → α
            'type': pi(
              'α',
              type,
              pi(
                'β',
                type,
                pi('self', app(c('Prod'), [bvar(1), bvar(0)]), bvar(2)),
                'implicit',
              ),
              'implicit',
            ),
          },
        ],
      }),
      module: 'X',
    ).convert();
    expect(r.problems, isEmpty);
    expect({
      for (final e in r.externs) e.leanName,
    }, isNot(contains('Prod.fst')));
    final eq = r.theorems.single.statement as IrBinary;
    // `λ self: α × β ↦ self.1`: the prelude's `fst` at the λ's own binder.
    final lam = eq.left as IrLam;
    expect(lam.binder.type, isA<IrBinary>());
    final (head, args) = appSpine(lam.body);
    expect(head, isA<IrConst>().having((h) => h.ref, 'ref', Prelude.fst.ref));
    expect(args.last, isA<IrBVar>().having((v) => v.index, 'index', 0));

    // A known structure's projection given its parameters alone: `λ self
    // ↦ self.x`, the field access.
    final known = LeanToIr(
      LeanExport.fromJson({
        'version': 1,
        'module': 'X.Thms',
        'declarations': [
          {
            'name': 'X.u',
            'kind': 'theorem',
            'levelParams': <String>[],
            'type': pi(
              'α',
              type,
              app(c('Eq'), [
                pi('_', app(c('X.S'), [bvar(0)]), bvar(1)),
                app(c('X.S.x'), [bvar(0)]),
                app(c('X.S.x'), [bvar(0)]),
              ]),
            ),
          },
        ],
        'constants': [
          {
            'name': 'X.S',
            'kind': 'inductive',
            'module': 'X.Defs',
            'levelParams': <String>[],
            'type': pi('α', type, type),
          },
          {
            'name': 'X.S.x',
            'kind': 'definition',
            'module': 'X.Defs',
            'levelParams': <String>[],
            // {α : Type} → (self : X.S α) → α
            'type': pi(
              'α',
              type,
              pi('self', app(c('X.S'), [bvar(0)]), bvar(1)),
              'implicit',
            ),
          },
        ],
      }),
      module: 'X',
      knownProjections: const {'X.S.x': (ConstRef('P', 'S'), 'x', 1)},
      knownHash: (_) => 'hash-of-S',
    ).convert();
    expect(known.problems, isEmpty);
    final knownEq = known.theorems.single.statement as IrBinary;
    final knownLam = knownEq.left as IrLam;
    expect(
      knownLam.body,
      isA<IrProj>()
          .having((p) => p.field, 'field', 'x')
          .having((p) => p.target, 'target', isA<IrBVar>()),
    );
  });

  group('Lean term operations (0.72.0)', () {
    test('β-reduction substitutes and lifts', () {
      // (fun x y => x) a b = a, with `a` a loose variable lifted back out.
      const body = LeanBVar(1);
      const f = LeanLam(
        'x',
        LeanBinderInfo.defaultInfo,
        LeanSort(LeanLevelZero()),
        LeanLam(
          'y',
          LeanBinderInfo.defaultInfo,
          LeanSort(LeanLevelZero()),
          body,
        ),
      );
      final r = leanBeta(f, const [LeanBVar(5), LeanBVar(7)]);
      expect(r, isA<LeanBVar>().having((v) => v.index, 'index', 5));
      // Under a binder of the body, an argument's variable is lifted.
      const g = LeanLam(
        'x',
        LeanBinderInfo.defaultInfo,
        LeanSort(LeanLevelZero()),
        LeanLam(
          'z',
          LeanBinderInfo.defaultInfo,
          LeanSort(LeanLevelZero()),
          LeanBVar(1),
        ),
      );
      final inner = leanBeta(g, const [LeanBVar(3)]) as LeanLam;
      expect(inner.body, isA<LeanBVar>().having((v) => v.index, 'index', 4));
      // Surplus arguments are applied.
      final applied = leanBeta(const LeanConst('f', []), const [LeanBVar(0)]);
      expect(applied, isA<LeanApp>());
    });

    test('levels and terms compare structurally', () {
      const u = LeanLevelParam('u');
      const v = LeanLevelParam('v');
      expect(leanSameLevel(u, u), isTrue);
      expect(leanSameLevel(u, v), isFalse);
      expect(leanSameLevel(u, const LeanLevelSucc(u)), isFalse);
      expect(leanSameTerm(const LeanSort(u), const LeanSort(v)), isFalse);
      expect(
        leanSameTerm(const LeanConst('T', [u]), const LeanConst('T', [v])),
        isFalse,
      );
      // A value at a use's levels: `u` becomes `v`, in constants and sorts.
      final substituted = leanSubstLevels(
        const LeanApp(LeanConst('T', [LeanLevelSucc(u)]), LeanSort(u)),
        {'u': v},
      );
      expect(
        leanSameTerm(
          substituted,
          const LeanApp(LeanConst('T', [LeanLevelSucc(v)]), LeanSort(v)),
        ),
        isTrue,
      );
    });

    test('variables past the substituted ones move down', () {
      // fun x => #2 at a: the body's #2 (outside the λ) is #1 after.
      final r = leanInstantiate(const LeanBVar(2), const [LeanBVar(9)]);
      expect(r, isA<LeanBVar>().having((v) => v.index, 'index', 1));
    });
  });
}
