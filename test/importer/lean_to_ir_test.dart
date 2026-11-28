// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:convert';
import 'dart:io';

import 'package:prooflang/prooflang.dart';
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

  test('foreign constants become externs; core logic does not', () {
    final ext = imported.externs.single;
    expect(ext.ref.name, 'NatPrime');
    expect(ext.leanName, 'Nat.Prime');
    expect(ext.leanModule, 'Mathlib.Data.Nat.Prime.Defs');
    expect(const IrPrinter().context(ext.params).$1, 'p: ℕ');
    expect(ext.type, IrSort.prop);
  });

  test('the statement reads as ProofLang mathematics', () {
    final t = imported.theorems.single;
    expect(t.ref.name, 'exists_infinite_primes');
    expect(
      const IrPrinter().sequent(t.context, t.statement),
      'n: ℕ ⊢ ∃ p: ℕ: n ≤ p ∧ NatPrime(p)',
    );
  });

  test('the proof cites the original Lean theorem', () {
    final proof = imported.theorems.single.proof as IrTacticProof;
    expect(proof.text, 'exact @Nat.exists_infinite_primes n');
    expect(imported.origins.values.single, 'Nat.exists_infinite_primes');
  });

  test('identity: same hash as the elaborated ProofLang it means', () {
    // What a person would write for this theorem. If the importer and the
    // elaborator agree on its meaning, the semantic hashes are equal.
    final c = compileOne(
      'extern NatPrime(p ∈ ℕ) → Prop = Nat.Prime '
      'from Mathlib.Data.Nat.Prime.Defs\n'
      'theorem exists_infinite_primes(n ∈ ℕ): ∃ p ∈ ℕ: n ≤ p ∧ NatPrime(p)\n',
    );
    // The theorem has no proof here: that is an info, not an error.
    expectClean(c);
    final m = moduleNamed(c, 'M');
    String hashOfDecl(
      Iterable<IrDecl> decls,
      Map<ConstRef, String> hashes,
      String name,
    ) => hashes[decls.firstWhere((d) => d.ref.name == name).ref]!;
    expect(
      hashOfDecl(imported.theorems, imported.hashes, 'exists_infinite_primes'),
      hashOfDecl(m.decls, m.hashes, 'exists_infinite_primes'),
    );
    expect(
      hashOfDecl(imported.externs, imported.hashes, 'NatPrime'),
      hashOfDecl(m.decls, m.hashes, 'NatPrime'),
    );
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
    expect(r.problems.map((p) => p.message), [
      'universe-polymorphic theorems',
      'only theorems are imported (this is a definition)',
    ]);
  });

  test('a newer exporter format is refused', () {
    expect(() => LeanExport.fromJson({'version': 99}), throwsFormatException);
  });
}
