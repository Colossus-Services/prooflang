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

void main() {
  late ImportedModule imported;
  late String source;

  setUp(() {
    final export = LeanExport.fromJson(
      jsonDecode(
        File('test/importer/fixtures/exists_infinite_primes.json')
            .readAsStringSync(),
      ) as Map<String, Object?>,
    );
    imported = LeanToIr(export, module: 'Imported').convert();
    source = const ImportPrinter().print(imported);
  });

  test('prints readable ProofLang', () {
    expect(source, '''
module Imported

import lean Mathlib.Data.Nat.Prime.Infinite

theorem exists_infinite_primes(n ∈ ℕ): ∃ p ≥ n: Prime(p)

proof exists_infinite_primes:
    by: exact @_root_.Nat.exists_infinite_primes n
''');
  });

  test('round trip: re-elaborating the output gives the imported hashes', () {
    final c = compileSources({'proj/Imported.prooflang': source});
    expectClean(c);
    final m = moduleNamed(c, 'Imported');
    for (final d in [...imported.externs, ...imported.theorems]) {
      expect(m.hashes[d.ref], imported.hashes[d.ref], reason: d.ref.name);
    }
  });

  test('Euler: std predicates are hypotheses, and the round trip holds', () {
    // Mathlib's `Nat.ModEq.pow_totient` (exporter output, v4.36.0). Its
    // `h : Nat.Coprime x n` maps to the std `Coprime` and must stay a
    // hypothesis, or re-elaboration would change the hash.
    final export = LeanExport.fromJson(
      jsonDecode(
        File('test/importer/fixtures/pow_totient.json').readAsStringSync(),
      ) as Map<String, Object?>,
    );
    final euler = LeanToIr(export, module: 'Imported').convert();
    expect(euler.problems, isEmpty);
    expect(euler.externs, isEmpty);
    final t = euler.theorems.single;
    expect(t.context.map((e) => e.kind), [
      ContextKind.variable,
      ContextKind.variable,
      ContextKind.hypothesis,
    ]);
    final printed = const ImportPrinter().print(euler);
    expect(
      printed,
      contains(
        'theorem pow_totient(x ∈ ℕ, n ∈ ℕ, h: Coprime(x, n)): '
        'x ^ totient(n) ≡ 1 (mod n)',
      ),
    );
    final c = compileSources({'proj/Imported.prooflang': printed});
    expectClean(c);
    expect(moduleNamed(c, 'Imported').hashes[t.ref], euler.hashes[t.ref]);
  });

  test('comment lines head the file', () {
    final s = const ImportPrinter().print(imported, comment: ['from Lean']);
    expect(s, startsWith('-- from Lean\n\nmodule Imported\n'));
  });

  group('readability rewrites keep the meaning', () {
    // Each statement is elaborated, printed back through the import
    // printer, and re-elaborated: the hash must not move.
    for (final src in [
      'theorem t(n ∈ ℕ): ∀ x ∈ ℕ: x > n → x ≥ 1',
      'theorem t(n ∈ ℕ): ∃ x ∈ ℕ: n < x ∧ x = x',
      'definition S → Set(ℕ): {1}\ntheorem t: ∀ x ∈ ℕ: x ∈ S → x ≥ 1',
      // Rewritten to `∀ ε > (0 : ℝ)`: the literal keeps its type.
      'theorem t: ∀ ε ∈ ℝ: ε > 0 → ε / 2 > 0',
      // Rewritten: the bound is a variable of x's type.
      'theorem t(n ∈ ℤ): ∀ x ∈ ℤ: x ≥ n → x ≥ n',
      // Not rewritten: the bound is an expression whose type is not
      // provable from its shape, so the condition stays in the body.
      'theorem t(n ∈ ℤ): ∀ x ∈ ℤ: x ≥ n + 1 → x ≥ n',
      // A finite set's builder is the prelude's `filter`, which has no name
      // to be called by: printed back as the builder (0.121.0).
      'theorem t(S: Finset(ℕ)): {x ∈ S | x > 1} = {x ∈ S | x > 1}',
    ]) {
      test(src, () {
        final c = compileOne(src);
        expectClean(c);
        final m = moduleNamed(c, 'M');
        final t = m.decls.whereType<IrTheorem>().single;
        final asImported = ImportedModule(
          module: 'M',
          externs: const [],
          theorems: [t.withProof(const IrTacticProof('rfl'))],
          hashes: m.hashes,
          problems: const [],
          origins: const {},
        );
        final printed = const ImportPrinter().print(asImported);
        final defs = src.contains('definition')
            ? '${src.split('\n').first}\n'
            : '';
        // Re-insert definitions the printer does not cover (only externs
        // and theorems are imported).
        final again = compileSources({
          'proj/M.prooflang': printed.replaceFirst(
            'module M\n',
            'module M\n\n$defs',
          ),
        });
        expectClean(again);
        expect(
          moduleNamed(again, 'M').hashes[t.ref],
          m.hashes[t.ref],
          reason: printed,
        );
      });
    }
  });

  test('a binder named as an outer one is primed, never shadowing '
      '(0.122.0)', () {
    // In an import the clash comes from an ascribed type, an extern's own,
    // whose binder is named as one of the theorem's (`bddAbove_pi`'s
    // `Function.eval`); here the source itself shadows, which gives the
    // printer the same IR names.
    const src = 'theorem t(x ∈ ℕ): (∀ x ∈ ℕ: x > 1 → x ≥ 1) ∧ x = x';
    final m = moduleNamed(compileOne(src), 'M');
    final t = m.decls.whereType<IrTheorem>().single;
    final printed = const ImportPrinter().print(
      ImportedModule(
        module: 'M',
        externs: const [],
        theorems: [t.withProof(const IrTacticProof('rfl'))],
        hashes: m.hashes,
        problems: const [],
        origins: const {},
      ),
    );
    // The inner binder and its uses are primed; the outer one's are not.
    expect(printed, contains("∀ x' > 1: x' ≥ 1"));
    expect(printed, contains('x = x'));
    final again = compileSources({'proj/M.prooflang': printed});
    expectClean(again);
    expect(moduleNamed(again, 'M').hashes[t.ref], m.hashes[t.ref]);
  });

  test('implicits nothing fixes are named where no type can be ascribed '
      '(0.86.0)', () {
    // `Elim`'s family `α` is fixed by no explicit argument it is applied
    // to, and its type there, `α(Dflt)`, holds `Dflt`'s instance, left to
    // Lean: no ascription can be printed, so the bare `Elim` read back
    // fixes nothing (`Equiv.piUnique_symm_apply`'s `uniqueElim`).
    const src = '''
extern class Inh(α: Sort(u)) → Sort(max(1, u)) = Inhabited

extern Dflt({α: Sort(u)}, self: Inh(α)) → α = Inhabited.default

extern Elim({ι: Sort(u)}, {α: ι → Sort(v)}, a: Inh(ι), x: α((Dflt: ι)), i: ι) → α(i) = Elim

theorem t(ι: Sort(u), inst: Inh(ι), β: ι → Sort(v)): Elim{ι := ι, α := β} = Elim{ι := ι, α := β}
''';
    final c = compileOne(src);
    expectClean(c);
    final m = moduleNamed(c, 'M');
    final t = m.decls.whereType<IrTheorem>().single;
    final printed = const ImportPrinter().print(
      ImportedModule(
        module: 'M',
        externs: m.decls.whereType<IrExtern>().toList(),
        theorems: [t.withProof(const IrTacticProof('rfl'))],
        hashes: m.hashes,
        problems: const [],
        origins: const {},
      ),
    );
    expect(printed, contains('Elim{ι := ι, α := β} = Elim{ι := ι, α := β}'));
    final again = compileSources({'proj/M.prooflang': printed});
    expectClean(again);
    expect(moduleNamed(again, 'M').hashes[t.ref], m.hashes[t.ref]);
  });

  group('since 0.134.0', () {
    // The import printer's text of [src]'s one theorem, which must read back
    // with its hash.
    String printedBack(String src) {
      final c = compileOne(src);
      expectClean(c);
      final m = moduleNamed(c, 'M');
      final t = m.decls.whereType<IrTheorem>().single;
      final printed = const ImportPrinter().print(
        ImportedModule(
          module: 'M',
          externs: m.decls.whereType<IrExtern>().toList(),
          definitions: m.decls.whereType<IrDefinition>().toList(),
          theorems: [t.withProof(const IrTacticProof('rfl'))],
          hashes: m.hashes,
          problems: const [],
          origins: const {},
        ),
      );
      final again = compileSources({'proj/M.prooflang': printed});
      expectClean(again);
      expect(
        moduleNamed(again, 'M').hashes[t.ref],
        m.hashes[t.ref],
        reason: printed,
      );
      return printed;
    }

    test('atTop alone has its type, where nothing else gives it', () {
      const proper =
          'extern FilterNeBot({α: Type(u)}, f: Filter(α)) → Prop = '
          'Filter.NeBot\n\n';
      expect(
        printedBack(
          '${proper}theorem t(α: Type, x: Preorder(α)): '
          'FilterNeBot((atTop: Filter(α)))\n',
        ),
        contains('FilterNeBot((atTop: Filter(α)))'),
      );
      // A limit's function gives it.
      expect(
        printedBack('theorem t(a: ℕ → ℝ, L: ℝ): Tendsto(a, atTop, nhds(L))\n'),
        contains('Tendsto(a, atTop, nhds(L))'),
      );
    });

    test("a proof of an unfolding's `∀ ⦃x⦄` is applied without x", () {
      // `h: SetPairwiseDisjoint(s, f)` applied as Lean's `h x hx`.
      final printed = printedBack('''
extern Within({α: Type(u)}, s: Set(α), r: α → Prop) → Prop = Within unfolds to ∀ ⦃x: α⦄: x ∈ s → r(x)

extern Holds({p: Prop}, h: p) → Prop = Holds

theorem t(α: Type, s: Set(α), r: α → Prop, h: Within(s, r), a: α, ha: a ∈ s): Holds(h(ha))
''');
      expect(printed, contains('Holds(h(ha))'));
    });

    test("and of a definition's (0.135.0)", () {
      final printed = printedBack('''
definition Within(α: Type, s: Set(α), r: α → Prop) → Prop: ∀ ⦃x: α⦄: x ∈ s → r(x)

extern Holds({p: Prop}, h: p) → Prop = Holds

theorem t(α: Type, s: Set(α), r: α → Prop, h: Within(α, s, r), a: α, ha: a ∈ s): Holds(h(ha))
''');
      expect(printed, contains('Holds(h(ha))'));
    });

    test("a stated instance's type is named where it is written otherwise", () {
      // `atTop` on the elements of `s`: its instance is on `Sub(…)`, which
      // `Elem(s)` unfolds to.
      final printed = printedBack('''
extern Sub({α: Type}, p: α → Prop) → Type = Subtype

extern Elem({α: Type}, s: Set(α)) → Type = Set.Elem unfolds to Sub((λ x: α ↦ x ∈ s))

extern SubOrder({α: Type}, a: Preorder(α), p: α → Prop) → Preorder(Sub(p)) = Subtype.preorder

theorem t(α: Type, x: Preorder(α), s: Set(α), β: Type, f: β → Elem(s), l: Filter(β)): Tendsto(f, l, atTop{SubOrder((λ y: α ↦ y ∈ s)), α := Elem(s)})
''');
      expect(printed, contains(', α := Elem(s)}'));
    });
  });
}
