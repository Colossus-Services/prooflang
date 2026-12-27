// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Since 0.78.0 the checker unfolds a non-recursive definition as Lean's
/// elaborator does (`Order.Preimage(f, s)(x, y)` is `s(f(x), f(y))`), and
/// meets `¬p` with `p → False`, Lean's definition of `Not`.
void main() {
  test(
    'a hypothesis whose type is a definition of a function type applies',
    () {
      // `r: Rel(α)`, `Rel(α)` defined as `α → α → Prop`: before 0.78.0 `r`
      // was no function (PL3002).
      expectClean(
        compileOne('''
definition Rel(α: Type) → Type: α → α → Prop
theorem t(α: Type, r: Rel(α), a: α): r(a, a) → r(a, a)
'''),
      );
    },
  );

  test('a recursive definition does not unfold', () {
    final c = compileOne('''
definition count(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        k + 1 ↦ count(k) + 1
''');
    expectClean(c);
    expect(c.environment.unfolding(const ConstRef('M', 'count')), isNull);
  });

  test('a non-recursive one unfolds to λ params ↦ body', () {
    final c = compileOne('definition Twice(n ∈ ℕ) → ℕ: n + n\n');
    expectClean(c);
    final env = c.environment;
    expect(env.definitionUnfolding(const ConstRef('M', 'Twice')), isA<IrLam>());
    // Not as a transparent extern's: instance search sees no definition.
    expect(env.unfolding(const ConstRef('M', 'Twice')), isNull);
  });

  group('a definition whose body leaves an instance to search (0.147.0)', () {
    const externs = '''
extern class C(α: Type) → Type = X.C from X
extern pick({α: Type}, inst: C(α), x: α) → α = X.pick from X
''';
    IrTerm? unfolded(String definition) {
      final c = compileOne('$externs$definition');
      expectClean(c);
      return c.environment.definitionUnfolding(const ConstRef('M', 'P'));
    }

    test('unfolds at its own instance parameter of that type', () {
      // Left a hole, it would match any instance.
      final value = unfolded(
        'definition P(α: Type, i: C(α), x: α) → α: pick(x)\n',
      ) as IrLam?;
      expect(value, isNotNull);
      expect(holdsHole(value!), isFalse);
      // λ α, i, x ↦ pick{i}(x): `i` is the second of three binders.
      final body = ((value.body as IrLam).body as IrLam).body;
      expect(appSpine(body).$2, const [
        IrBVar(2, 'α'),
        IrBVar(1, 'i'),
        IrBVar(0, 'x'),
      ]);
    });

    test('under a binder too', () {
      final value = unfolded(
        'definition P(α: Type, i: C(α)) → α → α: λ x: α ↦ pick(x)\n',
      );
      expect(value, isNotNull);
      expect(holdsHole(value!), isFalse);
    });

    test('keeps the hole where two parameters have the type', () {
      final value = unfolded(
        'definition P(α: Type, i: C(α), j: C(α), x: α) → α: pick(x)\n',
      );
      expect(value, isNotNull);
      expect(holdsHole(value!), isTrue);
    });

    test('and one that leaves something else does not unfold', () {
      // A hole at a type would match anything once unfolded.
      const hole = IrHole();
      final definition = IrDefinition(
        const ConstRef('M', 'P'),
        params: const [],
        type: const IrConst(ConstRef.std('ℕ')),
        value: const IrApp(IrConst(ConstRef('M', 'f')), hole),
      );
      expect(valueWithInstances(definition, (_) => null), isNull);
    });
  });

  test('instance search does not see through a definition', () {
    // `def Coll α := Set α`: Lean finds no `Membership α (Coll α)` from a
    // `Membership α (Set α)` instance, so neither does `∈` here.
    final c = compileOne('''
extern class Membership(α: Type, γ: Type) → Type = Membership from Init.Prelude
definition Coll(α: Type) → Type: (α → Prop) → Prop
theorem t(α: Type, inst: Membership(α, (α → Prop) → Prop), s: Coll(α), a: α): a ∈ s
''');
    expect(errorCodes(c), isNotEmpty);
  });

  test('DecidableEq(α) is a decision procedure for = (0.80.0)', () {
    // Lean's `DecidableEq α := (a b : α) → Decidable (a = b)`:
    // `Function.Injective.decidableEq`'s `λ a b ↦ …` meets it.
    expectClean(
      compileOne('''
definition d(α: Type, f: (a: α) → (b: α) → Decidable(a = b)) → DecidableEq(α): f
'''),
    );
  });

  test('¬p meets p → False, both ways', () {
    // `h: (∀ x: α: False) → False` given where `¬(∀ x: α: False)` is
    // expected (`Classical.choice_of_byContradiction'`), and the converse:
    // term bodies the checker elaborates.
    expectClean(
      compileOne('''
definition u(α: Type, h: ¬(∀ x ∈ α: false)) → ((∀ x ∈ α: false) → false): h
definition v(α: Type, h: (∀ x ∈ α: false) → false) → ¬(∀ x ∈ α: false): h
'''),
    );
  });
}
