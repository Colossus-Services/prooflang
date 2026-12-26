// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// A proof of an inclusion or of a negation applied as the function it is in
/// Lean (since 0.140.0): `h(hx)` proves `x ∈ t` from `h: s ⊆ t` and `hx: x ∈
/// s`, and `false` from `h: x ∉ s`.
void main() {
  /// The Lean generated for [source]'s module, which must compile cleanly
  /// and validate.
  String leanOf(String source) {
    final c = compileOne(source);
    expectClean(c);
    final env = c.environment;
    final m = moduleNamed(c, 'M');
    final validator = IrValidator(
      typeOf: (ref) => env[ref]?.type,
      structureOf: env.structure,
      unfoldingOf: env.unfolding,
      definitionUnfoldingOf: env.definitionUnfolding,
      leanNameOf: env.leanName,
    );
    expect(validator.validateModule(m), isEmpty);
    return LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(m, sourcePath: 'M.prooflang').text;
  }

  test('an inclusion of sets, its element left to infer', () {
    expect(
      leanOf(
        'theorem t(α: Type(u), s: Set(α), k: Set(α), h: s ⊆ k, x: α, '
        'hx: x ∈ s, p: (q: x ∈ k) → Prop): p(h(hx))\n',
      ),
      contains('p (@h x hx)'),
    );
  });

  test('negations', () {
    for (final (hypothesis, argument) in [
      ('x ∉ s', 'x ∈ s'),
      ('x ≠ y', 'x = y'),
      ('¬(x = y)', 'x = y'),
    ]) {
      expect(
        leanOf(
          'theorem t(α: Type(u), s: Set(α), x: α, y: α, h: $hypothesis, '
          'k: $argument, p: (q: false) → Prop): p(h(k))\n',
        ),
        contains('p (h k)'),
        reason: hypothesis,
      );
    }
  });

  const closure =
      'extern Closed({α: Type(u)}, {k: Set(α)}, n: ℕ) → (k ⊆ k) = Closed\n\n';

  test('a constant\'s, past its own parameters', () {
    // The element is Lean's to find too, as where the constant is written.
    final lean = leanOf(
      '${closure}theorem t(α: Type(u), k: Set(α), x: α, hx: x ∈ k, '
      'p: (q: x ∈ k) → Prop): p(Closed(1, hx))\n',
    );
    expect(lean, contains(' hx)'));
    expect(lean, isNot(contains(' x hx)')));
  });

  test('a structure\'s field, its element left out in Lean', () {
    const structure = '''
structure Sub(α: Type, s: Set(α)):
    size: ℕ

    laws:
        sub: s ⊆ s
        all: ∀ ⦃x: α⦄: x ∈ s → x ∈ s
        every: ∀ x: α: x ∈ s → x ∈ s

''';
    for (final (applied, lean) in [
      ('H.sub(hx)', 'H.sub hx'),
      ('H.all(hx)', 'H.all hx'),
      ('H.every(x, hx)', 'H.every x hx'),
    ]) {
      expect(
        leanOf(
          '${structure}theorem t(α: Type, s: Set(α), H: Sub(α, s), x: α, '
          'hx: x ∈ s, p: (q: x ∈ s) → Prop): p($applied)\n',
        ),
        contains('p ($lean)'),
        reason: applied,
      );
    }
  });

  test('a field\'s `≤` is read at the structure\'s arguments', () {
    // Only `T := Set(α)`, in `H`'s type, tells that it is an inclusion.
    expect(
      leanOf('''
structure Below(T: Type, i: LE(T), low: T, high: T):
    size: ℕ

    laws:
        le: low ≤ high

theorem t(α: Type, s: Set(α), k: Set(α), H: Below(Set(α), s, k), x: α, hx: x ∈ s, p: (q: x ∈ k) → Prop): p(H.le(hx))
'''),
      contains('p (H.le hx)'),
    );
  });

  /// `S ≤ T` at the type of subobjects [type] (declared by [extern]),
  /// applied to some proof.
  String order(String extern, String type) =>
      '${extern}theorem t(α: Type(u), s: $type, k: $type, h: s ≤ k, x: α, '
      'hx: s = k, p: Prop): h(hx) = h(hx)\n';

  test('an order of numbers or of a reversed kind is no function', () {
    expect(
      errorCodes(compileOne(order('', 'ℕ'))),
      contains(TypeCodes.notAFunction.id),
    );
    expect(
      errorCodes(
        compileOne(
          order('extern Up(α: Type(u)) → Type(u) = UpperSet\n\n', 'Up(α)'),
        ),
      ),
      contains(TypeCodes.notAFunction.id),
    );
  });

  test('a proof about another set is refused', () {
    expect(
      errorCodes(
        compileOne(
          'theorem t(α: Type(u), s: Set(α), k: Set(α), h: s ⊆ k, x: α, '
          'hx: x ∈ k, p: (q: x ∈ k) → Prop): p(h(hx))\n',
        ),
      ),
      contains(TypeCodes.typeMismatch.id),
    );
  });

  test('relationAsFunction reads `≤` by its type\'s Lean name', () {
    const type = ConstRef('M', 'S');
    const relation = IrBinary(
      IrBinaryOp.le,
      IrBVar(1, 's'),
      IrBVar(0, 't'),
      at: IrConst(type),
    );
    IrTerm? read(String lean) =>
        relationAsFunction(relation, leanNameOf: (_) => lean);
    expect(read('UpperSet'), isNull);
    expect(
      read('Subgroup'),
      isA<IrPi>()
          .having((p) => p.binder.info, 'info', BinderInfo.strictImplicit)
          .having(
            (p) => p.body,
            'body',
            const IrBinary(
              IrBinaryOp.implies,
              IrBinary(IrBinaryOp.mem, IrBVar(0, 'x'), IrBVar(2, 's')),
              IrBinary(IrBinaryOp.mem, IrBVar(0, 'x'), IrBVar(1, 't')),
            ),
          ),
    );
  });

  test('an empty list says its type where nothing else does', () {
    // `ListRotate{α := α}(nil, n)`: the name is ProofLang's alone, and Lean
    // was left to infer `α` from `[]`.
    final lean = leanOf(
      'extern Rotate({α: Type(u)}, l: List(α), n: ℕ) → List(α) = List.rotate\n\n'
      'theorem t(α: Type(u), n ∈ ℕ): Rotate{α := α}(nil, n) = nil\n',
    );
    expect(lean, contains('(List.nil : List α)'));
  });

  test('a result at a synonym\'s other side is ascribed in Lean', () {
    // `sSup s` at `α`, of a set of `OrderDual α` and where `OrderDual α` is
    // expected: Lean solved `α` from the expected type (0.140.0).
    final lean = leanOf('''
extern OrderDual(α: Type(u)) → Type(u) = OrderDual unfolds to α

extern Sup({α: Type(u)}, s: Set(α)) → α = Foo.sup

definition dual(α: Type, s: Set(OrderDual(α))) → OrderDual(α): Sup{α := α}(s)

definition plain(α: Type, s: Set(α)) → α: Sup(s)
''');
    expect(lean, contains('(Foo.sup (show Set α from s) : α)'));
    expect(lean, contains('  Foo.sup s\n'));
  });
}
