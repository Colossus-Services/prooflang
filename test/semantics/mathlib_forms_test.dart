// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// What the checker reads as Lean does since 0.71.0, for the statements of
/// Mathlib's `Data.Set.Basic` and `Logic.Basic`: `∈` over any collection
/// with a `Membership` instance, classes of propositions and families of
/// instances as instances, the expected type of a call before its
/// arguments where an implicit is applied, an implicit fixed by a value's
/// type at a theorem's own parameter, and membership in a set builder.
void main() {
  IrTheorem theorem(Compilation c) => declNamed(c, 'M', 't') as IrTheorem;

  group('membership over a Membership instance', () {
    const mem =
        'extern class Mem(α: Type(u), γ: Type(v)) → Type(max(u, v)) = '
        'Membership\n'
        '\n';

    test('a ∈ s, with s no set', () {
      final c = compileOne(
        '${mem}theorem t(α: Type, β: Type, m: Mem(α, β), s: β, a: α, b: α): '
        'a ∈ s → b ∉ s → a ≠ b\n',
      );
      expectClean(c);
    });

    test('a bounded binder, ∀ x ∈ s', () {
      final c = compileOne(
        '${mem}theorem t(α: Type, β: Type, m: Mem(α, β), s: β): '
        '∀ x ∈ s: x = x\n',
      );
      expectClean(c);
    });

    test('without the instance, still an error', () {
      final c = compileOne('theorem t(β: Type, s: β, a: ℕ): a ∈ s\n');
      expect(errorCodes(c), contains(TypeCodes.notASet.id));
    });

    test('a collection of a type not known yet picks no instance', () {
      // `Dflt`'s type is unsolved where `∀ x ∈ Dflt` needs a collection:
      // the instance in scope is no reason to make it `β`.
      final c = compileOne(
        '${mem}extern Dflt({γ: Type}) → γ = default\n'
        '\n'
        'theorem t(α: Type, β: Type, m: Mem(α, β)): ∀ x ∈ Dflt: x = x\n',
      );
      expect(errorCodes(c), contains(TypeCodes.notASetOrType.id));
    });

    test('only an instance of Lean\'s Membership', () {
      // Another class of the same shape is not Membership.
      final c = compileOne(
        'extern class Other(α: Type, γ: Type) → Type = Other\n'
        '\n'
        'theorem t(β: Type, o: Other(ℕ, β), s: β, a: ℕ): a ∈ s\n',
      );
      expect(errorCodes(c), contains(TypeCodes.notASet.id));
    });
  });

  group('instances', () {
    test('of a class of propositions', () {
      // Lean's `[h : Fact p]`: an instance, not a hypothesis.
      final c = compileOne(
        'extern class Fact(p: Prop) → Prop = Fact\n'
        '\n'
        'theorem t(p: Prop, h: Fact(p)): p\n',
      );
      expectClean(c);
      expect(theorem(c).context.last.kind, ContextKind.instance);
    });

    test('a family of instances', () {
      // Lean's `[∀ x, Decidable (P x)]`.
      final c = compileOne(
        'extern class Dec(p: Prop) → Type = Decidable\n'
        '\n'
        'theorem t(α: Type, P: α → Prop, d: (x: α) → Dec(P(x))): '
        '∀ x: α: P(x) → P(x)\n',
      );
      expectClean(c);
      expect(theorem(c).context.last.kind, ContextKind.instance);
    });

    test('a family of propositions\' instances, with a premise', () {
      // Lean's `[∀ x, P x → Fact (P x)]`.
      final c = compileOne(
        'extern class Fact(p: Prop) → Prop = Fact\n'
        '\n'
        'theorem t(α: Type, P: α → Prop, h: ∀ x: α: P(x) → Fact(P(x))): '
        '∀ x: α: P(x) → P(x)\n',
      );
      expectClean(c);
      expect(theorem(c).context.last.kind, ContextKind.instance);
    });

    test('an extern\'s parameter of a class of propositions too', () {
      // As for any class (language spec §4): `Function.invFun`'s `[Nonempty
      // α]`, left to instance search in calls and in the signature check.
      final c = compileOne(
        'extern class Nonempty(α: Sort(u)) → Prop = Nonempty\n'
        '\n'
        'extern InvFun({α: Sort(u)}, {β: Sort(v)}, inst: Nonempty(α), '
        'f: α → β) → (β → α) = Function.invFun\n'
        '\n'
        'theorem t(α: Sort(u), h: Nonempty(α), f: α → α): '
        'InvFun(f) = InvFun(f)\n',
      );
      expectClean(c);
      final extern = declNamed(c, 'M', 'InvFun') as IrExtern;
      expect(extern.params[2].kind, ContextKind.instance);
      final env = c.environment;
      final lean = LeanCodegen(
        typeOf: (r) => env[r]?.type,
        structureOf: env.structure,
        externOf: env.extern,
        planner: ProofPlanner(),
      ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
      expect(lean, contains('  Function.invFun f\n'));
    });
  });

  test('the expected type first, where an implicit is applied', () {
    // `Intro(a, Rfl)` against `∃ x, x = a`: from `Rfl : a = a` alone, `?p a
    // =?= (a = a)` could be `λ x ↦ x = x`; from the expected type, `p` is
    // `λ x ↦ x = a`, Lean's. `Rfl`'s `α` is then the theorem's own `α`,
    // through its `a`'s type.
    final c = compileOne(
      'extern Intro({α: Sort(u)}, {p: α → Prop}, w: α, h: p(w)) → '
      '(∃ x: α: p(x)) = Exists.intro\n'
      '\n'
      'extern Rfl({α: Sort(u)}, {a: α}) → (a = a) = rfl\n'
      '\n'
      'theorem t(α: Sort(u), a: α, h: ∃ x: α: x = a): '
      'h = (Intro(a, Rfl): ∃ x: α: x = a)\n',
    );
    expectClean(c);
    final t = theorem(c);
    List<IrTerm>? intro;
    List<IrTerm>? rfl;
    visitTerm(t.statement, (x, _) {
      final (head, args) = appSpine(x);
      if (head is! IrConst) return;
      if (head.ref.name == 'Intro') intro ??= args;
      if (head.ref.name == 'Rfl') rfl ??= args;
    });
    // `p`: λ x ↦ x = a, with `a` the theorem's (bound outside the λ).
    final p = intro![1] as IrLam;
    final body = p.body as IrBinary;
    expect(body.left, isA<IrBVar>().having((v) => v.index, 'index', 0));
    expect(body.right, isA<IrBVar>().having((v) => v.index, 'index', 2));
    // `Rfl`'s `α` and `a`: the theorem's, no hole.
    expect(rfl!.any((x) => x is IrHole), isFalse);
  });

  test('membership in a set builder is its predicate', () {
    // Set.decidableOfPred's shape: `Dec(p(a))` is `Dec(a ∈ {y | p(y)})`.
    final c = compileOne(
      'extern Dec(p: Prop) → Type = Decidable\n'
      '\n'
      'definition dec(α: Type, a: α, p: α → Prop, x: Dec(p(a))) → '
      'Dec(a ∈ {y: α | p(y)}): x\n',
    );
    expectClean(c);
  });

  test('non-membership in a set builder is its predicate negated', () {
    final c = compileOne(
      'extern Dec(p: Prop) → Type = Decidable\n'
      '\n'
      'definition dec(α: Type, a: α, p: α → Prop, x: Dec(¬p(a))) → '
      'Dec(a ∉ {y: α | p(y)}): x\n',
    );
    expectClean(c);
  });
}
