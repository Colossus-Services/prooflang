// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

const _primeExtern =
    'extern NatPrime(p ∈ ℕ) → Prop = Nat.Prime from Mathlib.Data.Nat.Prime.Defs\n';

void main() {
  group('parsing and printing', () {
    test('all parts of an extern declaration', () {
      final r = parseString(_primeExtern);
      expect(r.diagnostics, isEmpty);
      final d = r.module.declarations.single as ExternDecl;
      expect(d.name.name, 'NatPrime');
      expect(d.params!.single.names.single.name, 'p');
      expect(d.leanName.dotted, 'Nat.Prime');
      expect(d.leanModule!.dotted, 'Mathlib.Data.Nat.Prime.Defs');
    });

    test('`from` is optional; constants need no parameters', () {
      final d =
          parseString('extern Two → ℕ = Nat.two\n').module.declarations.single
              as ExternDecl;
      expect(d.params, isNull);
      expect(d.leanModule, isNull);
    });

    test('round-trips through the canonical printer', () {
      for (final src in [
        _primeExtern,
        'extern Two → ℕ = Nat.two\n',
        'extern Shift(n ∈ ℕ) → (ℕ → ℕ) = Nat.add\n',
        // Since 0.64.0: a Lean name with a keyword part, quoted.
        'extern BoolTrue → Bool = "Bool.true"\n',
      ]) {
        final first = parseString(src).module;
        final printed = const AstPrinter().printModule(first);
        expect(printed, src);
        expect(parseString(printed).module, first);
      }
    });

    test('a quoted Lean name has the same parts (0.64.0)', () {
      final d =
          parseString(
                'extern BoolNot(b: Bool) → Bool = "Bool.not" from Init.Prelude\n',
              ).module.declarations.single
              as ExternDecl;
      expect(d.leanName.dotted, 'Bool.not');
      expect(d.leanName.quoted, isTrue);
      // Only a name: anything else the generated Lean would take as a
      // term, or as more declarations, is refused.
      for (final bad in [
        'Bool..not',
        'Nat.add 1',
        'Bool.not (x)',
        r'True\naxiom cheat : False',
        'foo._@.M._hyg.12',
        'X.0.foo',
      ]) {
        final r = parseString('extern X → Bool = "$bad"\n');
        expect(r.diagnostics, isNotEmpty, reason: bad);
      }
      // Lean's own name characters are fine.
      for (final good in ["Nat.succ_le'", 'List.get?', 'Fin.x₁']) {
        final r = parseString('extern X → Bool = "$good"\n');
        expect(r.diagnostics, isEmpty, reason: good);
      }
    });

    test('`extern` stays an ordinary identifier elsewhere', () {
      final r = parseString(
        'definition extern → ℕ: 1\ntheorem t: extern = 1\n',
      );
      expect(r.diagnostics, isEmpty);
      expect(r.module.declarations, everyElement(isNot(isA<ExternDecl>())));
    });

    test('a missing `=` is explained', () {
      final d = parseString('extern P(n ∈ ℕ) → Prop\n').diagnostics.single;
      expect(d.code, ParseCodes.unexpectedToken);
      expect(d.hints, contains(contains('= Lean.name')));
    });

    test('recovery resumes at the next extern line', () {
      final r = parseString('theorem broken P\n$_primeExtern');
      expect(r.diagnostics.single.code, ParseCodes.expectedColon);
      expect(r.module.declarations.single, isA<ExternDecl>());
    });
  });

  group('elaboration and identity', () {
    test('an extern is typed and usable in statements', () {
      final c = compileOne('${_primeExtern}theorem t: ∃ p ∈ ℕ: NatPrime(p)\n');
      expect(errorCodes(c), isEmpty);
      final e = declNamed(c, 'M', 'NatPrime') as IrExtern;
      expect(e.leanName, 'Nat.Prime');
      expect(e.leanModule, 'Mathlib.Data.Nat.Prime.Defs');
    });

    test('uses are type-checked against the declared type', () {
      final c = compileOne('${_primeExtern}theorem t: NatPrime(true)\n');
      expect(errorCodes(c), ['PL3001']);
    });

    test('identity is the Lean constant, not the ProofLang name', () {
      final a = hashOf(
        'extern NatPrime(p ∈ ℕ) → Prop = Nat.Prime\n'
            'theorem t: ∀ n ∈ ℕ: NatPrime(n) → n ≥ 2',
        't',
      );
      final b = hashOf(
        'extern IsPrime(p ∈ ℕ) → Prop = Nat.Prime\n'
            'theorem t: ∀ n ∈ ℕ: IsPrime(n) → n ≥ 2',
        't',
      );
      final other = hashOf(
        'extern NatPrime(p ∈ ℕ) → Prop = Nat.Coprime\n'
            'theorem t: ∀ n ∈ ℕ: NatPrime(n) → n ≥ 2',
        't',
      );
      expect(a, b);
      expect(a, isNot(other));
    });
  });

  group('Lean generation', () {
    late String lean;
    setUp(() {
      final c = compileOne(
        '${_primeExtern}theorem two_prime: NatPrime(2)\n'
        'proof two_prime: by: exact Nat.prime_two\n',
      );
      final env = c.environment;
      lean = LeanCodegen(
        typeOf: (r) => env[r]?.type,
        structureOf: env.structure,
        externOf: env.extern,
        planner: ProofPlanner(),
      ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    });

    test('references print the Lean name', () {
      expect(lean, contains('theorem two_prime :\n    Nat.Prime 2 := by'));
    });

    test('the defining Lean module is imported', () {
      expect(lean, contains('import Mathlib.Data.Nat.Prime.Defs\n'));
    });

    test('Lean is made to check the declared type', () {
      expect(
        lean,
        contains(
          '-- extern NatPrime = Nat.Prime\n'
          'example (p : ℕ) : Prop :=\n'
          '  Nat.Prime p\n',
        ),
      );
    });

    test('no Lean declaration is created for the extern', () {
      expect(lean, isNot(contains('def NatPrime')));
    });
  });

  test('a quoted Lean name is used as the Lean constant (0.64.0)', () {
    final c = compileOne(
      'extern Bool → Type = Bool\n'
      'extern BoolTrue → Bool = "Bool.true"\n'
      'extern BoolNot(b: Bool) → Bool = "Bool.not"\n'
      'theorem t: BoolNot(BoolNot(BoolTrue)) = BoolTrue\n'
      'proof t: by: rfl\n',
    );
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(lean, contains('Bool.not (Bool.not Bool.true) = Bool.true'));
  });

  test('an implicit argument only the type fixes is written out (0.63.0)', () {
    // `Function.const {α} (β) (a : α) : β → α`, given `β` alone and
    // ascribed: Lean, like ProofLang, could not infer `α`, so the generated
    // Lean ascribes its type too (not `@` with every argument: a
    // hand-written extern need not list the constant's binders).
    final c = compileOne(
      'extern Const({α: Type}, β: Type, a: α, b: β) → α = Function.const\n'
      'theorem t: (Const(ℕ): ℕ → ℕ → ℕ) = (Const(ℕ): ℕ → ℕ → ℕ)\n'
      'proof t: by: rfl\n',
    );
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(lean, contains('(Function.const ℕ : ℕ → (ℕ → ℕ))'));
    expect(lean, isNot(contains('@Function.const')));
  });

  test('a signature check passes an implicit nothing fixes (0.71.0)', () {
    // Mathlib's `hidden {α} {a : α} : α`: the stated type `α` fixes `α`,
    // nothing fixes `a`, so the check is written `@hidden α a`. One whose
    // implicits the type fixes keeps Lean's inference (a hand-written
    // extern need not list the constant's binders).
    final c = compileOne(
      'extern Hidden({α: Sort(u)}, {a: α}) → α = hidden unfolds to a\n'
      'extern Id({α: Type}, a: α) → α = id\n',
    );
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(lean, contains(': α :=\n  @hidden α a\n'));
    expect(lean, contains('(@hidden α a : α) = (a) :='));
    expect(lean, contains(': α :=\n  id a\n'));
  });
}
