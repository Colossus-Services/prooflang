// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:prooflang/src/cli/import_command.dart';
import 'package:prooflang/src/cli/import_self_check.dart';
import 'package:prooflang/src/importer/ir_to_prooflang.dart';
import 'package:prooflang/src/importer/lean_export.dart';
import 'package:prooflang/src/importer/lean_to_ir.dart';
import 'package:test/test.dart';

import '../semantics/support.dart';

/// An import checked again only where something changed (since 0.156.0): each
/// round finds what checking it whole does, and what is written is checked
/// whole.
void main() {
  /// [source], a module `M`, as if it were imported from Lean.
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

  // As `stated_implicits_test.dart`'s: `other` reads back only with its implicit
  // arguments named, and `Law` too, which `lawful` mentions.
  const source = '''
extern Equiv(M: Type(u), N: Type(u)) → Type(u) = Equiv

extern Aut(M: Type(u)) → Type(u) = Aut unfolds to Equiv(M, M)

extern Coe({F: Type(u)}, {M: Type(u)}, f: F, x: M) → M = Coe

extern Same({F: Type(u)}, {G: Type(v)}, f: F) → Prop = Same

extern Law(M: Type(u), e: Aut(M)) → Same{G := ℕ}(e) = Law

extern Pair(n: ℕ, positive: n > 0) → Type = Pair

extern Positive → (3 > 0) = Three._proof_1

extern Three → Type = Three unfolds to Pair(3, Positive)

definition double(n: ℕ) → ℕ: n + n

theorem plain(M: Type(u), e: Equiv(M, M), x: M): Coe(e, x) = x

theorem other(M: Type(u), g: Aut(M) → Aut(M), e: Aut(M), x: M):
    Coe{F := Equiv(M, M)}(g(e), x) = x

theorem lawful(M: Type(u), e: Aut(M)): Law(M, e) = Law(M, e)

theorem three(p: Three): p = p

theorem doubled(n: ℕ): double(n) = n + n
''';

  /// Settles [imported] by a checker that also finds each round of its what
  /// [distort] makes of the mismatches, and expects of each round what checking
  /// it whole finds. How many rounds were not whole.
  (ImportOutcome, int) settleBothWays(
    ImportedModule imported,
    Iterable<String> Function(ImportedModule m) distort,
  ) {
    final checker = ImportChecker();
    var again = 0;
    ImportOutcome check(ImportedModule m) {
      final outcome = checker.check(m);
      final whole = importAndCheck(m);
      expect(outcome.mismatches, whole.mismatches);
      expect(
        outcome.compilation.elaboration.modules.map((m) => m.hashes),
        whole.compilation.elaboration.modules.map((m) => m.hashes),
      );
      expect(
        checker.printer.unprintable(m),
        const ImportPrinter().unprintable(m),
      );
      expect(checker.printer.print(m), const ImportPrinter().print(m));
      if (!outcome.isWhole) again++;
      return ImportOutcome(
        outcome.source,
        outcome.imported,
        {...outcome.mismatches, ...distort(m)}.toList(),
        outcome.diagnostics,
        outcome.compilation,
        isWhole: outcome.isWhole,
      );
    }

    final outcome = checkDroppingMismatches(
      imported,
      check,
      bulk: true,
      printer: checker.printer,
    );
    return (outcome, again);
  }

  test('each round finds what a whole check does', () {
    final (outcome, again) = settleBothWays(
      asImported(source),
      (_) => const [],
    );
    expect(outcome.mismatches, isEmpty);
    expect(outcome.imported.theorems, hasLength(5));
    expect(
      outcome.imported.statedImplicits.keys,
      containsAll(['other', 'Law']),
    );
    expect(again, greaterThan(1));
  });

  test('also where an unfolding is lost and declarations are dropped', () {
    final (outcome, _) = settleBothWays(
      asImported(source),
      (m) => [
        // As if these did not read back while they are so.
        for (final e in m.externs)
          if (e.ref.name == 'Three' && e.value != null) 'Three',
        for (final t in m.theorems)
          if (t.ref.name == 'plain') 'plain',
      ],
    );
    expect(outcome.mismatches, isEmpty);
    expect(
      outcome.imported.externs.singleWhere((e) => e.ref.name == 'Three').value,
      isNull,
    );
    expect(outcome.imported.theorems.map((t) => t.ref.name), [
      'other',
      'lawful',
      'three',
      'doubled',
    ]);
  });

  test('what is written was checked whole, and is what it was', () {
    final outcome = checkedImport(
      asImported(source),
      bulk: true,
      commentOf: (m) => ['${m.theorems.length} theorems'],
    );
    expect(outcome.isWhole, isTrue);
    expect(outcome.ok, isTrue);
    final before = checkDroppingMismatches(
      asImported(source),
      (m) => importAndCheck(m, comment: ['${m.theorems.length} theorems']),
      bulk: true,
    );
    expect(outcome.source, before.source);
    expect(outcome.source, startsWith('-- 5 theorems\n'));
    // With its proofs, which the rounds leave out.
    expect(
      moduleNamed(
        outcome.compilation,
        'M',
      ).decls.whereType<IrTheorem>().every((t) => t.proof != null),
      isTrue,
    );
  });

  test('one check is enough where everything reads back', () {
    final checker = ImportChecker();
    final outcome = checker.check(asImported('theorem t(n: ℕ): n + 0 = n\n'));
    expect(outcome.isWhole, isTrue);
    expect(outcome.ok, isTrue);
  });

  test('a term is read with each part it repeats as one object', () {
    final term = LeanExpr.fromJson({
      'k': 'shared',
      'terms': [
        {'k': 'const', 'n': 'Nat', 'ls': <Object>[]},
        {'k': 'app', 'f': 0, 'a': 0},
        {'k': 'app', 'f': 1, 'a': 1},
      ],
    });
    final app = term as LeanApp;
    expect(app.fn, same(app.arg));
    expect(((app.fn as LeanApp).fn as LeanConst).name, 'Nat');
  });
}
