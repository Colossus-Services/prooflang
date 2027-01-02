// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Implicit arguments the checker solves as Lean's elaborator does (since
/// 0.69.0): a value of a type not known yet, applied, is a function's; and
/// an implicit argument's type is its solution's.
void main() {
  /// The implicit arguments of the first application of [name] in the
  /// statement of theorem `t` of [c].
  List<IrTerm> implicitArgs(Compilation c, String name) {
    final t = declNamed(c, 'M', 't') as IrTheorem;
    List<IrTerm>? found;
    visitTerm(t.statement, (x, _) {
      if (found != null) return;
      final (head, args) = appSpine(x);
      if (head is IrConst && head.ref.name == name) found = args;
    });
    return found!;
  }

  test('a value of a type not known yet, applied, is a function', () {
    // `Dflt(3)`: Dflt's `α` is unknown when `3` is applied; it is `?A →
    // ?B`, solved by the argument and the other side: `ℕ → ℕ`.
    final c = compileOne(
      'extern Dflt({α: Sort(u)}) → α = Dflt\n'
      '\n'
      'theorem t(f: ℕ → ℕ): Dflt(3) = f(3)\n',
    );
    expectClean(c);
    final nat = Prelude.nat.term;
    expect(implicitArgs(c, 'Dflt').first, IrPi(IrBinder('x', nat), nat));
    // In Lean, the call at its own arity is written with its implicit
    // argument, then applied: Lean elaborates no argument of a function
    // whose type it does not know yet.
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(lean, contains('(@Dflt (ℕ → ℕ)) 3 = f 3'));
  });

  test('applied further, an instance hole is written too', () {
    // `Pick` takes an instance besides its `α`, which no family is: the
    // call at its arity is still written in full, `(@Pick (ℕ → ℕ) _) 3`.
    final c = compileOne(
      'extern class Inh(α: Sort(u)) → Sort(max(1, u)) = Inhabited\n'
      '\n'
      'extern Pick({α: Sort(u)}, inst: Inh(α)) → α = Pick\n'
      '\n'
      'theorem t(f: ℕ → ℕ): Pick(3) = f(3)\n',
    );
    expectClean(c);
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(lean, contains('(@Pick (ℕ → ℕ) _) 3 = f 3'));
  });

  test('a numeral is no function', () {
    // `2(x + 1)` is not `2 * (x + 1)`: a numeral's type is not made a
    // function's, so it stays an error.
    final c = compileOne('theorem t(x ∈ ℕ): 2(x + 1) = 2 * x + 2\n');
    expect(errorCodes(c), contains(TypeCodes.notAFunction.id));
  });

  test("an implicit argument's type is its solution's type", () {
    // `Trans(h, h2)`: `a = b` has no type argument, so `{α}` is fixed only
    // by `{a}`'s solution, `A: Sort(v)` (as `Eq.trans`'s, in Lean).
    final c = compileOne(
      'extern Trans({α: Sort(u)}, {a: α}, {b: α}, {c: α}, h: a = b, '
      'h2: b = c) → (a = c) = Eq.trans\n'
      '\n'
      'theorem t(A: Sort(v), B: Sort(v), C: Sort(v), h: A = B, h2: B = C): '
      'Trans(h, h2) = Trans(h, h2)\n',
    );
    expectClean(c);
    final args = implicitArgs(c, 'Trans');
    expect(args.first, const IrSort(LevelParam('v')));
    expect(args.any((a) => a is IrHole), isFalse);
  });

  group('the generated Lean (0.98.0)', () {
    /// The Lean module generated for [c]'s module [module].
    String leanOf(Compilation c, [String module = 'M']) {
      final env = c.environment;
      return LeanCodegen(
        typeOf: (r) => env[r]?.type,
        structureOf: env.structure,
        externOf: env.extern,
        planner: ProofPlanner(),
      ).generate(moduleNamed(c, module), sourcePath: '$module.prooflang').text;
    }

    // A class with one field, the instance argument of each use.
    const pointed =
        'class Pointed(α: Type):\n'
        '    pt: α\n'
        '\n';

    test('a definition at implicit and instance arguments only is in @ '
        'form', () {
      // `first{α := ℕ}`, not applied further and no family: Lean cannot
      // recover `α` from `first = first`, both sides the same unknown.
      final c = compileOne(
        '$pointed'
        'definition first({α: Type}, inst: Pointed(α)) → α: pt\n'
        '\n'
        'theorem t(inst: Pointed(ℕ)): first{α := ℕ} = first{α := ℕ}\n',
      );
      expectClean(c);
      expect(leanOf(c), contains('@M.first ℕ _ = @M.first ℕ _'));
    });

    test('an extern there keeps its ascription', () {
      // Its ProofLang binders need not be the Lean constant's, so not `@`.
      final c = compileOne(
        'extern class Inh(α: Sort(u)) → Sort(max(1, u)) = Inhabited\n'
        '\n'
        'extern Pick({α: Sort(u)}, inst: Inh(α)) → α = Pick\n'
        '\n'
        'theorem t: Pick{α := ℕ} = Pick{α := ℕ}\n',
      );
      expectClean(c);
      final lean = leanOf(c);
      expect(lean, isNot(contains('@Pick ℕ _ = @Pick ℕ _')));
      expect(lean, contains('(Pick : ℕ)'));
    });

    test('an imported extern there is in @ form', () {
      // `from …`: `import-lean` copied its binders from Lean's
      // (`OrderIso.prodComm{α := α, β := β}`).
      final c = compileOne(
        'extern class Inh(α: Sort(u)) → Sort(max(1, u)) = Inhabited\n'
        '\n'
        'extern Pick({α: Sort(u)}, inst: Inh(α)) → α = Pick from Foo.Bar\n'
        '\n'
        'theorem t: Pick{α := ℕ} = Pick{α := ℕ}\n',
      );
      expectClean(c);
      expect(leanOf(c), contains('@Pick ℕ _ = @Pick ℕ _'));
    });

    test('a class field applied further keeps its @ form', () {
      // `pt{α := ℕ → ℕ}(3)`: Lean elaborates no argument of a function
      // whose type it does not know yet.
      final c = compileOne(
        '$pointed'
        'theorem t(inst: Pointed(ℕ → ℕ)): pt{α := ℕ → ℕ}(3) = '
        'pt{α := ℕ → ℕ}(3)\n',
      );
      expectClean(c);
      expect(leanOf(c), contains('(@M.Pointed.pt (ℕ → ℕ) _) 3'));
    });

    test('a Lean constant named as a declaration of the module is '
        'qualified, its name escaped or not', () {
      // `opaque` is a Lean keyword, `«opaque»` in Lean: the module's
      // `M.«opaque»` still captures the extern's `«opaque»`.
      final c = compileOne(
        'extern Op(n ∈ ℕ) → ℕ = opaque\n'
        '\n'
        'definition opaque(n ∈ ℕ) → ℕ: n\n'
        '\n'
        'theorem t: Op(3) = Op(3)\n',
      );
      expectClean(c);
      expect(leanOf(c), contains('_root_.«opaque» 3 = _root_.«opaque» 3'));
    });

    test('a Lean constant named as a declaration of an enclosing '
        'namespace is qualified', () {
      // Module `A.B` inside `namespace A.B`: Lean's `twice` would be
      // `A.twice`, module `A`'s.
      final c = compileSources({
        'proj/A.prooflang': 'module A\ndefinition twice(n ∈ ℕ) → ℕ: n + n\n',
        'proj/A/B.prooflang':
            'module A.B\nimport A\n'
            'extern Twice(n ∈ ℕ) → ℕ = twice\n'
            '\n'
            'theorem t: Twice(3) = Twice(3)\n',
      }, project: true);
      expectClean(c);
      expect(leanOf(c, 'A.B'), contains('_root_.twice 3 = _root_.twice 3'));
    });

    test("a Lean constant that the module's own name makes one of its "
        'declarations is qualified (0.162.0)', () {
      // Module `A.Pi` inside `namespace A.Pi`: Lean's `Pi.twice` would be
      // `A.Pi.twice`. Not `Pi.thrice`, which the module does not declare.
      final c = compileSources({
        'proj/A/Pi.prooflang':
            'module A.Pi\n'
            'extern Twice(n ∈ ℕ) → ℕ = Pi.twice\n'
            '\n'
            'extern Thrice(n ∈ ℕ) → ℕ = Pi.thrice\n'
            '\n'
            'definition twice(n ∈ ℕ) → ℕ: n + n\n'
            '\n'
            'theorem t: Twice(3) = Thrice(twice(2))\n',
      }, project: true);
      expectClean(c);
      expect(
        leanOf(c, 'A.Pi'),
        contains('_root_.Pi.twice 3 = Pi.thrice (A.Pi.twice 2)'),
      );
    });

    test('a Lean constant named as a declaration of the module is '
        'qualified', () {
      // Inside the module's namespace, `twice` would be `M.twice`.
      final c = compileOne(
        'extern Twice(n ∈ ℕ) → ℕ = twice\n'
        '\n'
        'definition twice(n ∈ ℕ) → ℕ: n + n\n'
        '\n'
        'theorem t: Twice(3) = twice(3)\n',
      );
      expectClean(c);
      expect(leanOf(c), contains('_root_.twice 3 = M.twice 3'));
    });
  });
}
