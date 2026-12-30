// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'package:prooflang/prooflang.dart';
import 'package:prooflang/src/cli/import_command.dart';
import 'package:prooflang/src/importer/differing_implicits.dart';
import 'package:prooflang/src/importer/lean_export.dart';
import 'package:prooflang/src/importer/lean_to_ir.dart';
import 'package:test/test.dart';

import '../semantics/support.dart';

/// What an import writes since 0.140.0 where its text read back otherwise:
/// the implicit arguments ProofLang would infer otherwise than Lean's term
/// has them, by name, and a numeral that is a variable.
void main() {
  /// [source], a module `M`, as if it were imported from Lean: every theorem
  /// cites one.
  ImportedModule asImported(String source) {
    final c = compileOne(source);
    expectClean(c);
    final m = moduleNamed(c, 'M');
    return ImportedModule(
      module: 'M',
      externs: m.decls.whereType<IrExtern>().toList(),
      definitions: m.decls.whereType<IrDefinition>().toList(),
      theorems: [
        for (final t in m.decls.whereType<IrTheorem>())
          t.withProof(const IrTacticProof('rfl')),
      ],
      hashes: m.hashes,
      problems: const [],
      origins: {for (final d in m.decls) d.ref: 'Lean.${d.ref.name}'},
    );
  }

  // `Coe` is Mathlib's `⇑`, `Aut(M)` its `MulAut M`, an alias of the type of
  // equivalences `Equiv(M, M)`: ProofLang infers `F := Aut(M)`, the type of
  // `g(e)`, where Lean's term has `F := Equiv(M, M)`. (A variable or a
  // constant's application is ascribed there already; not this, nor `e⁻¹`.)
  const header = '''
extern Equiv(M: Type(u), N: Type(u)) → Type(u) = Equiv

extern Aut(M: Type(u)) → Type(u) = Aut unfolds to Equiv(M, M)

extern Coe({F: Type(u)}, {M: Type(u)}, f: F, x: M) → M = Coe

''';
  const plain =
      'theorem plain(M: Type(u), e: Equiv(M, M), x: M): '
      'Coe(e, x) = x\n\n';
  const other =
      'theorem other(M: Type(u), g: Aut(M) → Aut(M), e: Aut(M), x: M): '
      'Coe{F := Equiv(M, M)}(g(e), x) = x\n\n';

  group('an implicit argument inferred otherwise', () {
    for (final bulk in [true, false]) {
      test('is named, in that declaration only (bulk: $bulk)', () {
        final outcome = checkDroppingMismatches(
          asImported('$header$plain$other'),
          importAndCheck,
          bulk: bulk,
        );
        expect(outcome.ok, isTrue, reason: outcome.source);
        expect(outcome.imported.theorems.map((t) => t.ref.name), [
          'plain',
          'other',
        ]);
        expect(outcome.imported.statedImplicits.keys, ['other']);
        expect(
          outcome.source,
          stringContainsInOrder([
            'theorem plain(M: Type(u), e: Equiv(M, M), x: M): Coe(e, x) = x',
            'theorem other(',
            'Coe{F := Equiv(M, M), M := M}(g(e), x) = x',
          ]),
        );
      });
    }

    test('is named in an extern too, with no unfolding there (0.148.0)', () {
      // What theorems mention it were dropped with it
      // (`Triplet.tensorCongr`'s).
      final outcome = checkDroppingMismatches(
        asImported(
          'extern Equiv(M: Type(u), N: Type(u)) → Type(u) = Equiv\n\n'
          'extern Aut(M: Type(u)) → Type(u) = Aut\n\n'
          'extern Same({F: Type(u)}, {G: Type(v)}, f: F) → Prop = Same\n\n'
          'extern Law(M: Type(u), e: Aut(M)) → Same{G := ℕ}(e) = Law\n\n'
          'theorem t(M: Type(u), e: Aut(M)): Law(M, e) = Law(M, e)\n',
        ),
        importAndCheck,
        bulk: true,
      );
      expect(outcome.ok, isTrue, reason: outcome.source);
      expect(outcome.imported.statedImplicits.keys, contains('Law'));
      expect(outcome.source, contains('G := ℕ'));
      expect(outcome.imported.theorems, hasLength(1));
    });

    test("is no obstacle in an unfolding's proof, left to Lean (0.148.0)", () {
      // `Over.post`'s `Over.post._proof_5`: refused itself, it took the whole
      // unfolding with it.
      const source =
          'extern Pair(n: ℕ, positive: n > 0) → Type = Pair\n\n'
          'extern Positive → (3 > 0) = Three._proof_1\n\n'
          'extern Three → Type = Three unfolds to Pair(3, Positive)\n\n'
          'theorem plain(p: Three): p = p\n';
      ImportOutcome checking(ImportedModule m) {
        final outcome = importAndCheck(m);
        // As if the proof's own type read back otherwise.
        return m.externs.any((e) => e.ref.name == 'Positive')
            ? ImportOutcome(
                outcome.source,
                outcome.imported,
                {...outcome.mismatches, 'Positive'}.toList(),
                outcome.diagnostics,
                outcome.compilation,
              )
            : outcome;
      }

      final outcome = checkDroppingMismatches(
        asImported(source),
        checking,
        bulk: true,
      );
      expect(outcome.ok, isTrue, reason: outcome.source);
      expect(outcome.source, contains('unfolds to Pair(3, _)'));
      expect(outcome.source, isNot(contains('Positive')));
      expect(outcome.imported.theorems, hasLength(1));
    });

    test('a proof is left to Lean in the named unfoldings alone '
        '(0.149.0)', () {
      final m = asImported(
        'extern Pair(n: ℕ, positive: n > 0) → Type = Pair\n\n'
        'extern Positive → (3 > 0) = Three._proof_1\n\n'
        'extern Three → Type = Three unfolds to Pair(3, Positive)\n\n'
        'extern Third → Type = Third unfolds to Pair(3, Positive)\n\n'
        'theorem plain(p: Three, q: Third): p = p\n',
      );
      final source = importAndCheck(
        m.leavingProofs({'Positive'}, within: {'Three'}),
      ).source;
      expect(source, contains('= Three unfolds to Pair(3, _)'));
      expect(source, contains('= Third unfolds to Pair(3, Positive)'));
    });

    test('only the laws of what an unfolding writes out are left to Lean '
        '(0.150.0)', () {
      // `Sieve.functor`: a proof inside its data is of what is not known to
      // be a proposition, where `_` is refused.
      final m = asImported(
        'extern Pair(n: ℕ, positive: n > 0) → ℕ = Pair\n\n'
        'extern Positive → (3 > 0) = Three._proof_1\n\n'
        'extern Law → (Pair(3, Positive) > 0) = Three._proof_2\n\n'
        'extern Three → ℕ = Three unfolds to Pair(Pair(3, Positive), Law)\n\n'
        'theorem plain: Three = Three\n',
      );
      final names = {'Positive', 'Law'};
      expect(
        importAndCheck(m.leavingProofs(names, lawsOnly: true)).source,
        contains('unfolds to Pair(Pair(3, Positive), _)'),
      );
      expect(
        importAndCheck(m.leavingProofs(names)).source,
        contains('unfolds to Pair(Pair(3, _), _)'),
      );
    });

    test('a λ giving a proof is left to Lean whole (0.149.0)', () {
      // `ConeMorphism.mk f (λ j ↦ …)`: a hole for the body alone is no
      // argument, and was refused as an unknown name.
      final m = asImported(
        'extern Family(positive: (∀ n: ℕ: n + 1 > 0)) → Type = Family\n\n'
        'extern Positive(n: ℕ) → (n + 1 > 0) = All._proof_1\n\n'
        'extern All → Type = All unfolds to Family(λ n: ℕ ↦ Positive(n))\n\n'
        'theorem plain(p: All): p = p\n',
      );
      final outcome = importAndCheck(m.leavingProofs({'Positive'}));
      expect(outcome.source, contains('= All unfolds to Family(_)'));
      expect(outcome.ok, isTrue, reason: outcome.source);
    });

    test('names only the constants whose arguments differ', () {
      final outcome = checkDroppingMismatches(
        asImported(
          '${header}extern Id({M: Type(u)}, x: M) → M = Id\n\n'
          'theorem other(M: Type(u), g: Aut(M) → Aut(M), e: Aut(M), x: M): '
          'Coe{F := Equiv(M, M)}(g(e), Id(x)) = Id(x)\n',
        ),
        importAndCheck,
        bulk: true,
      );
      expect(outcome.ok, isTrue, reason: outcome.source);
      expect(outcome.imported.statedImplicits['other']!.map((r) => r.name), [
        'Coe',
      ]);
      expect(outcome.source, contains('Id(x)'));
      expect(outcome.source, isNot(contains('Id{')));
    });

    test('is named once the definition it is stated with reads back '
        '(0.147.0)', () {
      // As `lim._proof_4`, on `limMap`: `Last` is at fault itself, but reads
      // back only once `Used`, by way of the definition, `P` and `Q`, does.
      // Naming goes from `Q` to `P`, so `Last` is tried again then.
      const cycle = '(g: Aut(ℕ) → Aut(ℕ), e: Aut(ℕ), x: ℕ';
      const stated = 'Coe{F := Equiv(ℕ, ℕ)}(g(e), x) = x';
      final outcome = checkDroppingMismatches(
        asImported('''
${header}extern Both({p: Prop}, h: p, q: Prop) → Prop = Both

extern Used({A: Sort(v)}, f: A) → Prop = Used

extern Q$cycle) → ($stated) = Q

extern P$cycle, h: Both(Q(g, e, x), $stated)) → Prop = P unfolds to x = x

definition D(n: ℕ) → Prop: Used(P)

extern Last(d: D(0),${cycle.substring(1)}) → ($stated) = Last

theorem t: 1 = 1
'''),
        importAndCheck,
        bulk: true,
      );
      expect(outcome.ok, isTrue, reason: outcome.source);
      expect(outcome.imported.problems, isEmpty);
      expect(
        outcome.imported.statedImplicits.keys,
        unorderedEquals(['Q', 'P', 'Last']),
      );
    });

    /// What [checkDroppingMismatches] makes of [source] where [mismatched] tells
    /// what does not read back, by whether a name is printed with its implicit
    /// arguments, or has its unfolding still.
    ImportOutcome settled(
      String source,
      Set<String> Function(
        bool Function(String) isNamed,
        bool Function(String) unfolds,
      )
      mismatched,
    ) => checkDroppingMismatches(asImported(source), (m) {
      final outcome = importAndCheck(m);
      final names = {for (final e in m.externs) e.ref.name};
      return ImportOutcome(
        outcome.source,
        outcome.imported,
        {
          ...outcome.mismatches,
          ...mismatched(
            m.statedImplicits.containsKey,
            (name) =>
                m.externs.any((e) => e.ref.name == name && e.value != null),
          ).intersection(names),
        }.toList(),
        outcome.diagnostics,
        outcome.compilation,
      );
    }, bulk: true);

    test('one that fails when named does not take another with it (0.155.0)', () {
      // As `SheafedSpace.forget`, beside `TopCat.Presheaf.pushforward`: named,
      // `Bad` breaks `Uses`, which `Good` mentions.
      final outcome = settled(
        'extern Bad → ℕ = Bad unfolds to 1\n\n'
        'extern Uses → (Bad = Bad) = Uses\n\n'
        'extern Takes(h: Bad = Bad) → ℕ = Takes\n\n'
        'extern Good → ℕ = Good unfolds to Takes(Uses)\n\n'
        'theorem plain: Good = Good\n',
        (isNamed, unfolds) => {
          if (unfolds('Bad')) 'Bad',
          if (unfolds('Bad') && isNamed('Bad')) 'Uses',
          if (!isNamed('Good') || unfolds('Bad') && isNamed('Bad')) 'Good',
        },
      );
      expect(outcome.ok, isTrue, reason: outcome.source);
      expect(outcome.source, contains('= Good unfolds to Takes(Uses)'));
      expect(outcome.source, isNot(contains('= Bad unfolds')));
    });

    test('what an import that starts over had settled stays so (0.155.0)', () {
      // As `AlgebraicGeometry.Modules.Sheaf`, which starts over with more of its
      // definitions as externs: `Apart`'s unfolding fails for a reason of its
      // own, `OnD`'s may fail for the definition `D` it mentions.
      String source(String d) =>
          'extern Apart → ℕ = Apart unfolds to 1\n\n'
          '$d\n\n'
          'extern OnD → ℕ = OnD unfolds to D(1)\n\n'
          'theorem plain: Apart = Apart\n';
      // Lean.D as a definition, and as the extern it becomes.
      final first = asImported(source('definition D(n: ℕ) → ℕ: n'));
      final second = asImported(source('extern D(n: ℕ) → ℕ = Lean.D'));
      // The unfoldings each module checked has, after starting over.
      final after = <Set<String>>[];
      var startedOver = false;
      final outcome = checkDroppingMismatches(
        first,
        (m) {
          final unfolding = {
            for (final e in m.externs)
              if (e.value != null) e.ref.name,
          };
          if (startedOver) after.add(unfolding);
          final outcome = importAndCheck(m);
          return ImportOutcome(
            outcome.source,
            outcome.imported,
            {
              ...outcome.mismatches,
              ...unfolding,
              for (final d in m.definitions) d.ref.name,
            }.toList(),
            outcome.diagnostics,
            outcome.compilation,
          );
        },
        bulk: true,
        reconvert: (opaque) {
          expect(opaque, {'Lean.D'});
          startedOver = true;
          return second;
        },
      );
      expect(outcome.ok, isTrue, reason: outcome.source);
      expect(after.first, {'OnD'});
      expect(after.last, isEmpty);
    });

    test('nothing is named where all reads back', () {
      final outcome = checkDroppingMismatches(
        asImported('$header$plain'),
        importAndCheck,
        bulk: true,
      );
      expect(outcome.ok, isTrue);
      expect(outcome.imported.statedImplicits, isEmpty);
    });

    test('what naming does not help is dropped, as before', () {
      final m = asImported('$header$plain$other');
      final outcome = checkDroppingMismatches(
        ImportedModule(
          module: m.module,
          externs: m.externs,
          theorems: m.theorems,
          // A hash no printed form has: another mismatch than an implicit's.
          hashes: {
            for (final MapEntry(:key, :value) in m.hashes.entries)
              key: key.name == 'plain' ? 'none' : value,
          },
          problems: m.problems,
          origins: m.origins,
        ),
        importAndCheck,
        bulk: true,
      );
      expect(outcome.imported.theorems.map((t) => t.ref.name), ['other']);
      expect('${outcome.imported.problems}', contains('Lean.plain'));
    });
  });

  test("a constructor that does not read back is dropped before its "
      'projections (0.152.0)', () {
    // `PresheafOfModules.mk`: with it went `PresheafOfModules.obj`, and all
    // that is stated of a presheaf of modules.
    const source =
        'extern Box(n: ℕ) → Type = Box\n\n'
        'extern BoxMk(n: ℕ, value: ℕ) → Box(n) = Box.mk\n\n'
        'extern BoxValue(n: ℕ, self: Box(n)) → ℕ = Box.value '
        'projects field 1 of BoxMk\n\n'
        'theorem projected(b: Box(1)): BoxValue(1, b) = BoxValue(1, b)\n\n'
        'theorem made: BoxMk(1, 2) = BoxMk(1, 2)\n';
    ImportOutcome checking(ImportedModule m) {
      final outcome = importAndCheck(m);
      // As if the constructor's own type read back otherwise; the clause that
      // names it then does too.
      return m.externs.any((e) => e.ref.name == 'BoxMk')
          ? ImportOutcome(
              outcome.source,
              outcome.imported,
              {...outcome.mismatches, 'BoxMk', 'BoxValue'}.toList(),
              outcome.diagnostics,
              outcome.compilation,
            )
          : outcome;
    }

    final outcome = checkDroppingMismatches(
      asImported(source),
      checking,
      bulk: true,
    );
    expect(outcome.ok, isTrue, reason: outcome.source);
    expect(outcome.imported.theorems.map((t) => t.ref.name), ['projected']);
    expect(outcome.source, isNot(contains('projects field')));
    expect('${outcome.imported.problems}', contains('Lean.BoxMk'));
  });

  test('differingImplicits compares a constant\'s implicits in order', () {
    // As [other], its implicit left to ProofLang.
    const inferred =
        'theorem inferred(M: Type(u), g: Aut(M) → Aut(M), e: Aut(M), x: M): '
        'Coe(g(e), x) = x\n';
    final m = moduleNamed(compileOne('$header$other$inferred'), 'M');
    final byName = {for (final d in m.decls) d.ref.name: d};
    IrTerm? typeOf(ConstRef ref) {
      final e = m.decls.whereType<IrExtern>().where((e) => e.ref == ref);
      return e.isEmpty
          ? null
          : e.first.params.reversed.fold<IrTerm>(
              e.first.type,
              (t, p) => IrPi(p.binder, t),
            );
    }

    final other_ = byName['other']!;
    expect(differingImplicits(other_, other_, typeOf), isEmpty);
    expect(
      differingImplicits(
        other_,
        byName['inferred']!,
        typeOf,
      ).map((ref) => ref.name),
      ['Coe'],
    );
  });

  test('a numeral that is a variable is Lean\'s constant', () {
    // `∀ (R : Type) (n : ℕ) [i : OfNat R n], OfNat.ofNat n = OfNat.ofNat n`,
    // refused before 0.140.0.
    const zero = {'k': 'zero'};
    const one = {'k': 'succ', 'l': zero};
    const type = {'k': 'sort', 'l': one};
    Map<String, Object?> leanConst(
      String name, [
      List<Object> levels = const [],
    ]) => {'k': 'const', 'n': name, 'ls': levels};
    Map<String, Object?> app(Object fn, List<Object> args) =>
        args.fold<Object>(fn, (f, a) => {'k': 'app', 'f': f, 'a': a})
            as Map<String, Object?>;
    Map<String, Object?> bvar(int index) => {'k': 'bvar', 'i': index};
    Map<String, Object?> pi(
      String name,
      Object domain,
      Object body, [
      String info = 'default',
    ]) => {'k': 'pi', 'n': name, 'bi': info, 't': domain, 'b': body};
    final nat = leanConst('Nat');
    // Under `R`, `n`, `i`.
    final numeral = app(leanConst('OfNat.ofNat'), [bvar(2), bvar(1), bvar(0)]);
    Map<String, Object?> constant(String name, String kind, Object of) => {
      'name': name,
      'kind': kind,
      'module': 'Init.Prelude',
      'levelParams': const <String>[],
      'type': of,
    };
    final outcome = importAndCheck(
      LeanToIr(
        LeanExport.fromJson({
          'version': 1,
          'module': 'X',
          'declarations': [
            {
              ...constant(
                'Foo.t',
                'theorem',
                pi(
                  'R',
                  type,
                  pi(
                    'n',
                    nat,
                    pi(
                      'i',
                      app(leanConst('OfNat'), [bvar(1), bvar(0)]),
                      app(leanConst('Eq', [one]), [bvar(2), numeral, numeral]),
                      'instImplicit',
                    ),
                  ),
                ),
              ),
            },
          ],
          'constants': [
            {
              ...constant(
                'OfNat',
                'inductive',
                pi('α', type, pi('n', nat, type)),
              ),
              'class': true,
            },
            constant(
              'OfNat.ofNat',
              'definition',
              pi(
                'α',
                type,
                pi(
                  'x',
                  nat,
                  pi(
                    'self',
                    app(leanConst('OfNat'), [bvar(1), bvar(0)]),
                    bvar(2),
                    'instImplicit',
                  ),
                ),
                'implicit',
              ),
            ),
          ],
        }),
        module: 'Imported',
      ).convert(),
    );
    expect(outcome.imported.problems, isEmpty);
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(outcome.source, contains('OfNatOfNat(n)'));
  });
}
