// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Explicit instances, `f{i}` (since 0.75.0, `doc/language_spec.md` §5.3):
/// the instance argument stated, in the IR in its parameter's place
/// (no hole for search), and in Lean the `@f _ i a b` form.
void main() {
  /// The Lean generated for loose module `M` of [source], which must
  /// compile cleanly.
  String leanOf(String source) {
    final c = compileOne(source);
    expectClean(c);
    final env = c.environment;
    final codegen = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    );
    final m = moduleNamed(c, 'M');
    return codegen.generate(m, sourcePath: c.graph['M']!.parsed.file.uri).text;
  }

  IrTerm statementOf(String source) =>
      (declNamed(compileOne(source), 'M', 't') as IrTheorem).statement;

  group('the order and lattice operators', () {
    const twoOrders = '''
theorem t(α: Type, x: LE(α), y: LE(α), a: α, b: α): le{x}(a, b) → le{y}(a, b)
''';

    test('`le{x}(a, b)` is `LE.le` at `x`, the instance in its place', () {
      final c = compileOne(twoOrders);
      expectClean(c);
      final statement = statementOf(twoOrders) as IrBinary;
      final (head, args) = appSpine(statement.left);
      expect((head as IrConst).ref, Prelude.instanceForms['le']!.ref);
      // α, then x (not a hole), then a and b.
      expect(args, hasLength(4));
      expect(args[1], isNot(isA<IrHole>()));
      expect(args[1], isNot(args[0]));
    });

    test('Lean is given the instance by position', () {
      final lean = leanOf(twoOrders);
      expect(lean, contains('@LE.le α x a b → @LE.le α y a b'));
    });

    test('an explicit instance is part of the meaning', () {
      const atX = 'theorem t(α: Type, x: LE(α), a: α): le{x}(a, a)\n';
      const searched = 'theorem t(α: Type, x: LE(α), a: α): a ≤ a\n';
      expect(hashOf(atX, 't'), isNot(hashOf(searched, 't')));
    });

    test('`lt`, `max` and `min` too, and `max{i}` alone is a function', () {
      const source = '''
theorem t(α: Type, i: Max(α), j: Min(α), k: LT(α), f: (α → α → α) → Prop, a: α):
    f(max{i}) ∧ lt{k}(min{j}(a, a), max{i}(a, a))
''';
      final lean = leanOf(source);
      expect(lean, contains('f (@Max.max α i)'));
      expect(
        lean,
        contains('@LT.lt α k (@Min.min α j a a) (@Max.max α i a a)'),
      );
    });

    test('without braces, `le` is no name; `max` is the prelude\'s', () {
      expect(
        errorCodes(compileOne('theorem t(a: ℕ): le(a, a)\n')),
        contains('PL2006'),
      );
      expectClean(compileOne('theorem t(a: ℕ): max(a, a) = a\n'));
    });

    test('an extern of the same Lean constant is not the instance form', () {
      // `Pi.sup_apply`'s over-applied `Max.max` imports as this extern,
      // hashed as one: given the form's identity on re-elaboration, the
      // two would not match (an `extern … = Nat.Prime` still gets the
      // prelude's `Prime` identity).
      final c = compileOne(
        'extern MaxMax({α: Type(u)}, self: Max(α), a: α, b: α) → α = '
        'Max.max from Init.Prelude\n',
      );
      expectClean(c);
      final hash = moduleNamed(c, 'M').hashes[const ConstRef('M', 'MaxMax')];
      expect(hash, isNot(startsWith('std:')));
    });

    test('an imported declaration named like the operator comes first', () {
      // As `max(x, y)` resolves to A's `max`, so does `max{i}(x, y)`.
      final c = compileSources({
        'proj/A.prooflang': '''
module A
extern class C(α: Type) → Type = X.C from X
extern max({α: Type}, inst: C(α), a: α, b: α) → α = X.max from X
''',
        'proj/B.prooflang': '''
module B
import A
theorem t(α: Type, i: C(α), x: α): max{i}(x, x) = x
''',
      });
      expectClean(c);
      final t = declNamed(c, 'B', 't') as IrTheorem;
      final (head, _) = appSpine((t.statement as IrBinary).left);
      expect((head as IrConst).ref, const ConstRef('A', 'max'));
    });

    test('a local named like the operator is no instance form', () {
      expect(
        errorCodes(
          compileOne('theorem t(le: ℕ → ℕ → Prop, x: ℕ): le{x}(x, x)\n'),
        ),
        contains('PL2017'),
      );
    });
  });

  group('declared constants', () {
    const ext = '''
extern class C(α: Type) → Type = X.C from X
extern pick({α: Type}, inst: C(α), a: α) → α = X.pick from X
''';

    test('braces fill an extern\'s instance parameter', () {
      final lean = leanOf(
        '${ext}theorem t(α: Type, i: C(α), j: C(α), a: α): '
        'pick{i}(a) = pick{j}(a)\n',
      );
      expect(lean, contains('@X.pick α i a = @X.pick α j a'));
    });

    test('a ProofLang definition\'s too', () {
      final lean = leanOf('''
${ext}definition twice({α: Type}, inst: C(α), a: α) → α: pick(a)
theorem t(α: Type, i: C(α), a: α): twice{i}(a) = a
''');
      expect(lean, contains('@M.twice α i a = a'));
    });

    test('the instance is checked against its parameter\'s type', () {
      expect(
        errorCodes(
          compileOne('${ext}theorem t(α: Type, a: α): pick{a}(a) = a\n'),
        ),
        contains('PL3001'),
      );
    });

    test('more instances than instance parameters is an error', () {
      expect(
        errorCodes(
          compileOne(
            '${ext}theorem t(α: Type, i: C(α), a: α): pick{i, i}(a) = a\n',
          ),
        ),
        contains('PL3003'),
      );
    });

    group('after a call (0.80.0)', () {
      const trailing = '''
extern class C(α: Type) → Type = X.C from X
extern D(α: Type, inst: C(α)) → Prop = X.D from X
extern E(α: Type, inst: C(α), x: α) → Prop = X.E from X
''';

      test('braces after the arguments fill the instance after them', () {
        final lean = leanOf(
          '${trailing}theorem t(α: Type, i: C(α), j: C(α)): D(α){i} → D(α){j}\n',
        );
        expect(lean, contains('@X.D α i → @X.D α j'));
      });

      test('and the call goes on after them', () {
        final lean = leanOf(
          '${trailing}theorem t(α: Type, i: C(α), a: α): E(α){i}(a)\n',
        );
        expect(lean, contains('@X.E α i a'));
      });

      test('without braces the trailing instance is searched, as before', () {
        final lean = leanOf('${trailing}theorem t(α: Type, i: C(α)): D(α)\n');
        expect(lean, isNot(contains('@X.D')));
      });

      test('the expected type reaches the call\'s arguments', () {
        // `intro(a, h){i}` where `∃ x ∈ α: x = a` is expected: `?p` from
        // the expected type (`λ x ↦ x = a`), not from `h: a = a` alone
        // (`λ x ↦ x = x`), as without braces.
        expectClean(
          compileOne('''
$trailing
extern intro({α: Type}, {p: α → Prop}, w: α, h: p(w), inst: C(α)) → (∃ x ∈ α: p(x)) = X.intro from X
definition d(α: Type, i: C(α), a: α, h: a = a) → (∃ x ∈ α: x = a): intro(a, h){i}
'''),
        );
      });

      test('an operator\'s name takes braces before its arguments only', () {
        final c = compileOne(
          'theorem t(α: Type, i: LE(α), a: α): le(a, a){i}\n',
        );
        expect(errorCodes(c), contains('PL2017'));
        expect(
          c.diagnostics.map((d) => d.message).join(),
          contains('an operator takes it before them'),
        );
      });

      test('too many, or after an operator\'s call, is an error', () {
        expect(
          errorCodes(
            compileOne('${trailing}theorem t(α: Type, i: C(α)): D(α){i, i}\n'),
          ),
          contains('PL3003'),
        );
        expect(
          errorCodes(
            compileOne(
              'theorem t(α: Type, i: Max(α), a: α): max(a, a){i} = a\n',
            ),
          ),
          contains('PL2017'),
        );
      });
    });

    test('the prelude\'s topology and order functions too (0.130.0)', () {
      final lean = leanOf(
        'theorem t(α: Type(u), s: TopologicalSpace(α), t: TopologicalSpace(α), '
        'a: α): nhds{s}(a) = nhds{t}(a)\n'
        'theorem u(α: Type(u), x: Preorder(α), y: Preorder(α)): '
        'atTop{x} = atTop{y}\n'
        'theorem v(α: Type, β: Type, s: TopologicalSpace(α), '
        't: TopologicalSpace(α), v: TopologicalSpace(β), f: α → β, a: α): '
        'Continuous{s, v}(f) → ContinuousAt{t, v}(f, a)\n',
      );
      expect(lean, contains('@nhds α s a = @nhds α t a'));
      expect(lean, contains('@Filter.atTop α x = @Filter.atTop α y'));
      expect(
        lean,
        contains('@Continuous α β s v f → @ContinuousAt α β t v f a'),
      );
    });

    test('a prelude function that is no instance form takes none', () {
      expect(
        errorCodes(
          compileOne('theorem t(S: Finset(ℕ), i: ℕ): card{i}(S) = 0\n'),
        ),
        contains('PL2017'),
      );
    });
  });
}
