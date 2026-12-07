// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Binder kinds (since 0.77.0, `doc/language_spec.md` §4.1): implicit and
/// strict-implicit `∀` binders, Lean's `∀ {x : α}` and `∀ ⦃x : α⦄`, and
/// explicit parameters of a class type, Lean's `(s : Setoid α)`.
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

  group('implicit ∀ binders', () {
    const implicit = '''
theorem t(α: Type, p: α → α → Prop, h: ∀ {a, b: α}: p(a, b) → p(b, a)): true
''';
    const strict = '''
theorem t(α: Type, p: α → Prop, h: ∀ ⦃a: α⦄: p(a) → p(a)): true
''';

    test('parse, print and read back, ⦃⦄ and its ASCII {{}} alike', () {
      for (final (source, printed) in [
        (implicit, 'h: (∀ {a, b: α}: p(a, b) → p(b, a))'),
        (strict, 'h: (∀ ⦃a: α⦄: p(a) → p(a))'),
        (strict.replaceAll('⦃', '{{').replaceAll('⦄', '}}'), '⦃a: α⦄'),
      ]) {
        final parsed = parseString('module M\n$source');
        expect(parsed.diagnostics, isEmpty, reason: source);
        final text = const AstPrinter().printModule(parsed.module);
        expect(text, contains(printed));
        expect(parseString(text).module, parsed.module);
      }
    });

    test('the ASCII braces must be adjacent', () {
      for (final spaced in ['∀ { {a: ℕ}}: a = a', '∀ {{a: ℕ} }: a = a']) {
        expect(
          parseString('module M\ntheorem t: $spaced\n').diagnostics,
          isNotEmpty,
          reason: spaced,
        );
      }
    });

    test('an implicit hypothesis parameter keeps its kind in the meaning', () {
      // `{h: P}` as a parameter and `∀ {h: P}:` in the statement are the
      // same (and not `P → Q`, which an explicit one is).
      final asParameter = hashOf('theorem t(p: Prop, {h: p}): true\n', 't');
      expect(asParameter, hashOf('theorem t(p: Prop): ∀ {h: p}: true\n', 't'));
      expect(
        asParameter,
        isNot(hashOf('theorem t(p: Prop, h: p): true\n', 't')),
      );
    });

    test('diagnostics show the binder kind', () {
      final t = declNamed(compileOne(strict), 'M', 't') as IrTheorem;
      expect(
        const IrPrinter().term(t.context.last.binder.type, ['α', 'p']),
        startsWith('∀ ⦃a: α⦄:'),
      );
    });

    test('a nested set literal still lexes and parses as sets', () {
      final r = parseExpressionString('{{1}, {2}}');
      expect(r.diagnostics, isEmpty);
      expect(r.expr, isA<SetLiteralExpr>());
    });

    test('the binder kind is in the IR and the meaning', () {
      final t = declNamed(compileOne(implicit), 'M', 't') as IrTheorem;
      final h = t.context.last.binder.type as IrQuant;
      expect(h.binder.info, BinderInfo.implicit);
      final s = declNamed(compileOne(strict), 'M', 't') as IrTheorem;
      expect(
        (s.context.last.binder.type as IrQuant).binder.info,
        BinderInfo.strictImplicit,
      );
      expect(
        hashOf(implicit, 't'),
        isNot(hashOf(implicit.replaceAll('{a, b: α}', 'a, b: α'), 't')),
      );
    });

    test('Lean is given the binder information', () {
      expect(leanOf(implicit), contains('∀ {a : α}, ∀ {b : α}, p a b → p b a'));
      expect(leanOf(strict), contains('∀ ⦃a : α⦄, p a → p a'));
    });

    test('`∃ {x}` is no binder', () {
      expect(
        parseString('module M\ntheorem t: ∃ {x: ℕ}: x = x\n').diagnostics,
        isNotEmpty,
      );
    });
  });

  group('implicit Π types (0.79.0)', () {
    const source = '''
theorem t(ι: Type, α: ι → Type, f: {i: ι} → α(i) → α(i), g: ⦃i: ι⦄ → α(i) → α(i)): true
''';

    test('parse, print and read back, {{}} too', () {
      for (final text in [
        source,
        source.replaceAll('⦃', '{{').replaceAll('⦄', '}}'),
      ]) {
        final parsed = parseString('module M\n$text');
        expect(parsed.diagnostics, isEmpty, reason: text);
        final printed = const AstPrinter().printModule(parsed.module);
        expect(printed, contains('f: {i: ι} → α(i) → α(i)'));
        expect(printed, contains('g: ⦃i: ι⦄ → α(i) → α(i)'));
        expect(parseString(printed).module, parsed.module);
      }
    });

    test('a set is still a set: `{x: T | P}`, `{a, b}`', () {
      expect(
        parseExpressionString('{x: ℕ | x > 0}').expr,
        isA<SetBuilderExpr>(),
      );
      expect(parseExpressionString('{a, b}').expr, isA<SetLiteralExpr>());
    });

    test('the binder kind is in the IR, and Lean is given it', () {
      final t = declNamed(compileOne(source), 'M', 't') as IrTheorem;
      expect(
        (t.context[2].binder.type as IrPi).binder.info,
        BinderInfo.implicit,
      );
      expect(
        (t.context[3].binder.type as IrPi).binder.info,
        BinderInfo.strictImplicit,
      );
      final lean = leanOf(source);
      expect(lean, contains('{i : ι} → α i → α i'));
      expect(lean, contains('⦃i : ι⦄ → α i → α i'));
    });

    test('a local with implicit binders is applied as @f in Lean', () {
      // The IR gives `motive` its implicit `a`, `b` too: `@motive a b h`.
      final lean = leanOf('''
theorem t(α: Type, R: α → α → Prop, motive: {a: α} → {b: α} → (x: R(a, b)) → Prop, a: α, b: α, h: R(a, b)): motive(h) → motive(h)
''');
      expect(lean, contains('@motive a b h → @motive a b h'));
    });

    test('an introduced implicit λ is fun {…} in Lean', () {
      final lean = leanOf('''
definition pick({α: Type}, a: α) → α: a
definition pick2 → {α: Type} → (a: α) → α: pick
''');
      expect(lean, contains('fun {α : Type} =>'));
    });

    test('the introduced λ captures no name of the term', () {
      // `n + 1` against `{n: ℕ} → ℕ` is the outer `n` plus one: the λ's
      // variable is inaccessible, as Lean's.
      final c = compileOne('definition k(n: ℕ) → ({n: ℕ} → ℕ): n + 1\n');
      // (The type's own `{n}` shadows the parameter: a warning, rightly.)
      expect(c.diagnostics.where((d) => d.isError), isEmpty);
      final k = declNamed(c, 'M', 'k') as IrDefinition;
      final lam = k.value as IrLam;
      // The body mentions the parameter (BVar 1 under the λ), not BVar 0.
      expect(hasLooseBVar(lam.body, 0), isFalse);
      expect(hasLooseBVar(lam.body, 1), isTrue);
    });

    test('a hypothesis of the very implicit type is given as it is', () {
      // `h: ∀ {x}: P(x)` where `∀ {x}: P(x)` is expected, and through a
      // definition of that type: no λ, which `h` alone would not fit.
      expectClean(
        compileOne('''
definition Foo(α: Type, P: α → Prop) → Prop: ∀ {x: α}: P(x)
definition a(α: Type, P: α → Prop, h: ∀ {x: α}: P(x)) → (∀ {x: α}: P(x)): h
definition b(α: Type, P: α → Prop, h: Foo(α, P)) → (∀ {x: α}: P(x)): h
'''),
      );
    });

    test('a written λ takes the explicit binders after the implicit', () {
      // Lean's `fun a => a` against `{α : Type} → α → α`.
      expectClean(
        compileOne('definition id2 → ({α: Type} → (a: α) → α): λ a ↦ a\n'),
      );
    });

    test('against an implicit ∀, a term is read under its binder', () {
      // `propext` as `∀ {a, b: Prop}: (a ↔ b) → a = b`: `Iff.eq`.
      expectClean(
        compileOne('''
extern propext({a: Prop}, {b: Prop}, h: a ↔ b) → (a = b) = propext from Init.Core
definition eq_of_iff → (∀ {a, b: Prop}: (a ↔ b) → a = b): propext
'''),
      );
    });
  });

  group('explicit parameters of a class type', () {
    const quotient = '''
extern class Setoid(α: Type) → Type = Setoid from Init.Core
extern Quotient({α: Type}, (s: Setoid(α))) → Type = Quotient from Init.Core
theorem t(α: Type, r: Setoid(α), x: Quotient(r)): x = x
''';

    test('is a variable the caller passes, not an instance', () {
      final c = compileOne(quotient);
      expectClean(c);
      final q = declNamed(c, 'M', 'Quotient') as IrExtern;
      expect(q.params.last.kind, ContextKind.variable);
      expect(leanOf(quotient), contains('(x : Quotient r)'));
    });

    test('an implicit one is implicit, not an instance', () {
      // Lean's `Quotient.congr {ra : Setoid α}`: filled by unification.
      final c = compileOne('''
$quotient
extern congr({α: Type}, {ra: Setoid(α)}, x: Quotient(ra)) → Quotient(ra) = Quotient.congr from X
''');
      expectClean(c);
      final e = declNamed(c, 'M', 'congr') as IrExtern;
      expect(e.params[1].kind, ContextKind.variable);
      expect(e.params[1].binder.info, BinderInfo.implicit);
    });

    test('without the parentheses it is an instance, as before', () {
      final c = compileOne(
        quotient.replaceFirst('(s: Setoid(α))', 's: Setoid(α)'),
      );
      // `Quotient(r)` then passes an instance explicitly: an error.
      expect(errorCodes(c), isNotEmpty);
    });

    test('prints with its parentheses and reads back', () {
      final parsed = parseString('module M\n$quotient');
      expect(parsed.diagnostics, isEmpty);
      final text = const AstPrinter().printModule(parsed.module);
      expect(text, contains('Quotient({α: Type}, (s: Setoid(α)))'));
      expect(parseString(text).module, parsed.module);
    });
  });
}
