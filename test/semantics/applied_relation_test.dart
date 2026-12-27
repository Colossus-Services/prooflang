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

  test('a relation that abbreviates a set has its `∈` and `⊆`', () {
    // Mathlib's `SetRel`, an `abbrev` (0.141.0); another type a set by
    // definition may have a `Membership` of its own, so it has none here.
    const relation =
        'extern SetRel(α: Type(u), β: Type(v)) → Type(max(u, v)) = SetRel '
        'unfolds to Set(α × β)\n\n';
    final lean = leanOf(
      '${relation}theorem t(α: Type(u), r: SetRel(α, α), s: SetRel(α, α), '
      'p: α × α, h: r ⊆ s): p ∈ r → p ∈ s\n',
    );
    expect(lean, contains('p ∈ r'));
    expect(lean, contains('r ⊆ s'));

    final other = compileOne(
      'extern Lang(α: Type(u)) → Type(u) = Lang unfolds to Set(α)\n\n'
      'theorem t(α: Type(u), l: Lang(α), x: α): x ∈ l\n',
    );
    expect(
      other.diagnostics.map((d) => d.message),
      contains("expected a set, but 'l' has type Lang(α)"),
    );
  });

  test('a result shown at what its synonym unfolds to says the synonym', () {
    // `LipschitzWith K (l.map f).prod` (0.141.0): given `α → α` alone, Lean
    // looked for a product of functions, not of `Function.End α`.
    final lean = leanOf('''
extern End(α: Type(u)) → Type(u) = Foo.End unfolds to α → α

extern Product({M: Type(u)}, l: List(M)) → M = Foo.product

extern Good({α: Type(u)}, f: α → α) → Prop = Foo.Good

theorem of_product(α: Type, l: List(End(α))): Good{α := α}(Product(l))

theorem of_variable(α: Type, f: End(α)): Good{α := α}(f)
''');
    expect(
      lean,
      contains('Foo.Good (show α → α from (Foo.product l : Foo.End α))'),
    );
    expect(lean, contains('Foo.Good (show α → α from f)'));
  });

  test('so does one at a type with an instance left to search (0.147.0)', () {
    // `GaloisConnection (Submodule.annihilator : … → (Ideal R)ᵒᵈ) …`: Lean
    // read the function's own type, and so the order not reversed.
    const externs = '''
extern OrderDual(α: Type(u)) → Type(u) = OrderDual unfolds to α

extern class Ring(R: Type(u)) → Type(u) = Foo.Ring

extern Ideal(R: Type(u), a: Ring(R)) → Type(u) = Foo.Ideal

extern annihilator({R: Type(u)}, a: Ring(R), I: Ideal(R)) → Ideal(R) = Foo.annihilator
''';
    final lean = leanOf('''
$externs
extern Connection({α: Type(u)}, {β: Type(u)}, l: α → β) → Prop = Foo.Connection

theorem t(R: Type, a: Ring(R)): Connection{α := Ideal(R), β := OrderDual(Ideal(R))}(annihilator)
''');
    expect(lean, contains('(show Foo.Ideal R → OrderDual (Foo.Ideal R) from '));

    // Where the declared type itself leaves an instance to search, only one the
    // use has too: not where the constant takes it as `{a : Ring R}`
    // (`Quotient.liftOn' {s₁ : Setoid α} …`'s `Setoid.r a b`).
    String lifted(String parameter, String given) => leanOf('''
$externs
extern related({R: Type(u)}, a: Ring(R), x: R) → Type = Foo.related

extern lift({R: Type(u)}, {β: Type(u)}, $parameter, x: R, h: related(x) → β) → ℕ = Foo.lift

theorem t(R: Type, a: Ring(R), x: R, h: related(x) → R): lift{β := OrderDual(R)$given}(x, h) = 0
''');
    const shown = '(show Foo.related x → OrderDual R from h)';
    expect(lifted('a: Ring(R)', ''), contains(shown));
    expect(lifted('{a: Ring(R)}', ', a := a'), isNot(contains(shown)));
  });

  test('but not a proof at one (0.147.0)', () {
    // `InfHom.mk f (map_sup' f)`: its proposition read again from text puts
    // `min a b` at the dual type `f` is on, which has no `Min`.
    String leanWith(String resultType) => leanOf('''
extern OrderDual(α: Type(u)) → Type(u) = OrderDual unfolds to α

extern class Ring(R: Type(u)) → Type(u) = Foo.Ring

extern Good({R: Type(u)}, a: Ring(R), x: R) → $resultType = Foo.Good

extern use({R: Type(u)}, a: Ring(R), {β: Type(u)}, x: R, h: (y: β) → Good(x)) → ℕ = Foo.use

theorem t(R: Type, a: Ring(R), x: R, h: (y: R) → Good(x)): use{β := OrderDual(R)}(x, h) = 0
''');
    expect(
      leanWith('Type'),
      contains('(show OrderDual R → Foo.Good x from h)'),
    );
    expect(leanWith('Prop'), isNot(contains('(show OrderDual R')));
  });
}
