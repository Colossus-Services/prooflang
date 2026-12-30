// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import '../semantics/support.dart';

/// The Lean text of statements about several instances of one class (since
/// 0.134.0), as Mathlib's lattice of topologies has them. Lean itself checks
/// these forms on `Mathlib.Topology.Order` and `Mathlib.Topology.Bases`
/// (`import_roundtrip_topology_test.dart`).
void main() {
  // With [shadows], [source] is warned about, and compiles.
  String lean(String source, {bool shadows = false}) {
    final c = compileOne(source);
    if (shadows) {
      expect(c.diagnostics.where((d) => d.isError), isEmpty);
    } else {
      expectClean(c);
    }
    final env = c.environment;
    return LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      unfoldingOf: env.anyUnfolding,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
  }

  test('a family of instances search cannot choose from is `{t : …}`', () {
    // `[t : ι → TopologicalSpace α]` is an error in Lean: "invalid binder
    // annotation" for a class whose argument nothing determines.
    final text = lean(
      'theorem t(ι: Type, α: Type, t: ι → TopologicalSpace(α), a: α): a = a\n',
    );
    expect(text, contains('{t : ι → TopologicalSpace α}'));
  });

  test('…and one whose class mentions its argument stays an instance', () {
    final text = lean(
      'theorem t(ι: Type, X: ι → Type, t: (i: ι) → TopologicalSpace(X(i)), '
      'i: ι, a: X(i)): a = a\n',
    );
    expect(text, contains('[t : '));
    expect(text, isNot(contains('{t : ')));
  });

  test('…and so is an instance under a hypothesis (0.145.0)', () {
    // `[h : a = 0 → Ready a]` is "invalid parametric local instance"
    // (`ENat.iInf_mul'`'s `h₀ : a = 0 → Nonempty ι`).
    final text = lean(
      'extern class Ready(n: ℕ) → Prop = Ready from Foo\n'
      'theorem t(a: ℕ, h: a = 0 → Ready(a)): a = a\n',
    );
    expect(text, contains('{h : (a = 0) → Ready a}'));
  });

  test('an arrow from a class binds it, as an instance (0.145.0)', () {
    // `Ready a → size a = 0` leaves `size a`'s instance to no one
    // (`eq_of_localization_maximal`'s `∀ (P) (_ : P.IsMaximal), …`).
    const ready =
        'extern class Ready(n: ℕ) → Prop = Ready from Foo\n'
        'extern size(n: ℕ, i: Ready(n)) → ℕ = size from Foo\n';
    expect(
      lean('${ready}theorem t: ∀ a: ℕ: Ready(a) → size(a) = 0\n'),
      contains('∀ _ : Ready a, (size a = 0)'),
    );
    // Any other hypothesis stays an arrow.
    expect(
      lean('${ready}theorem t: ∀ a: ℕ: a = 0 → a = a\n'),
      contains('(a = 0) → (a = a)'),
    );
  });

  test('a quantifier over a set of instances types its variable', () {
    // `∀ t ∈ T, …` leaves `t` a plain variable, which search does not see;
    // with its class it is an instance in the body.
    final forAll = lean(
      'theorem t(α: Type, T: Set(TopologicalSpace(α)), f: α → α): '
      '∀ t ∈ T: Continuous{t, t}(f)\n',
    );
    expect(forAll, contains('∀ t : TopologicalSpace α, t ∈ T → '));
    final exists = lean(
      'theorem t(α: Type, T: Set(TopologicalSpace(α)), f: α → α): '
      '∃ t ∈ T: Continuous{t, t}(f)\n',
    );
    expect(exists, contains('∃ t : TopologicalSpace α, t ∈ T ∧ '));
  });

  test("an extern's universe under `max … (v + 1)` is given", () {
    // Lean is "stuck at solving universe constraint" on `HasEquiv α`.
    expect(
      lean(
        'extern class HasEquiv(α: Sort(u)) → Sort(max(u, v + 1)) = HasEquiv '
        'from Init.Core\n',
      ),
      contains('HasEquiv.{u, v} α'),
    );
    // `max s r =?= max s ?r` it solves; `ULift` declares its levels in the
    // other order, so written ones would be wrong.
    expect(
      lean(
        'extern ULift(α: Type(s)) → Type(max(s, r)) = ULift from '
        'Init.Prelude\n',
      ),
      isNot(contains('ULift.{')),
    );
  });

  test('…but not one a parameter states, which Lean takes from it', () {
    // `Prefunctor.{v₁, v₂, u₁, u₂}` in Lean, not in the order of mention;
    // `[Quiver.{v, u} V]` gives `v` (0.143.0).
    final text = lean(
      'extern class Quiver.{v, u}(V: Type(u)) → Type(max(u, v)) = Quiver '
      'from Mathlib.Combinatorics.Quiver.Basic\n'
      'extern Arrows(V: Type(u), a: Quiver.{v, u}(V)) → Type(max(u + 1, v + '
      '1)) = Arrows from Foo\n',
    );
    expect(text, contains('  Arrows V\n'));
  });

  test("an extern's instance hidden by a later one is given (0.143.0)", () {
    // `AEStronglyMeasurable [m : MeasurableSpace α] {m₀ : MeasurableSpace
    // α}`: Lean's search would find `m₀` for both.
    const space =
        'extern class Space(α: Type) → Type = Space from Foo\n'
        'extern class Other(α: Type) → Type = Other from Foo\n';
    expect(
      lean(
        '${space}extern Both(α: Type, m: Space(α), {m₀: Space(α)}, a: α) → '
        'Prop = Both from Foo\n',
      ),
      contains('  @Both α m m₀ a\n'),
    );
    // One of another class, or of another type, hides nothing.
    expect(
      lean(
        '${space}extern Two(α: Type, β: Type, m: Space(α), n: Space(β), '
        'o: Other(α), a: α, b: β) → Prop = Two from Foo\n',
      ),
      contains('  Two α β a b\n'),
    );
  });

  test("an extern's hypothesis with an implicit binder is given as it is "
      '(0.143.0)', () {
    // `Sylow.directProductOfNormal`'s `hn : ∀ {p} [Fact p.Prime], …`.
    final text = lean(
      'extern Uses((h: ∀ {p: ℕ}: p = p), (k: ∀ p: ℕ: p = p)) → Prop = Uses '
      'from Foo\n',
    );
    expect(text, contains('  Uses @h k\n'));
  });

  test('atTop has its type where nothing else gives it', () {
    // "typeclass instance problem is stuck" on `Filter.NeBot Filter.atTop`.
    expect(
      lean(
        'extern FilterNeBot({α: Type(u)}, f: Filter(α)) → Prop = '
        'Filter.NeBot from Mathlib.Order.Filter.Defs\n'
        'theorem t(α: Type, x: Preorder(α)): '
        'FilterNeBot((atTop: Filter(α)))\n',
      ),
      contains('Filter.NeBot (Filter.atTop : Filter α)'),
    );
    // A limit's function gives it.
    expect(
      lean('theorem t(a: ℕ → ℝ, L: ℝ): Tendsto(a, atTop, nhds(L))\n'),
      contains('Filter.Tendsto a Filter.atTop (nhds L)'),
    );
  });

  group('0.137.0', () {
    // `Act M A`, a class with no output, and `Pair s s'`, one of proofs.
    const classes = '''
extern class Act(M: Type, A: Type) → Type = Act from Foo

extern class Pair(s: ℕ, s': outParam(ℕ)) → Prop = Pair from Foo

extern Holds({α: Type}, a: α) → Prop = Holds from Foo

extern Hom(A: Type, B: Type) → Type = Hom from Foo

extern Equiv(s: ℕ, {s': ℕ}, i: Pair(s, s'), M: Type) → Type = Equiv from Foo

''';

    test('a type its result does not fix is not ascribed', () {
      // `(Equiv s M : Type)` tells Lean nothing of `s'`, which search finds.
      final text = lean(
        '${classes}theorem t(s: ℕ, r: ℕ, i: Pair(s, r), M: Type, '
        "e: Equiv(s){s' := r}(M)): Holds(e)\n",
      );
      expect(text, contains('(e : Equiv s M)'));
    });

    test('a function given no explicit argument has its type', () {
      // Its class's implicit is a hole, so no `@` form states it.
      final text = lean(
        '${classes}extern class Sg(A: Type) → Type = Sg from Foo\n\n'
        'extern conv({A: Type}, {a: Sg(A)}, f: Hom(A, A)) → Hom(A, A) = conv '
        'from Foo\n\n'
        'theorem t(A: Type, i: Sg(A)): Injective(conv{A := A})\n',
      );
      expect(text, contains('(conv : Hom A A → Hom A A)'));
    });

    test("an implicit only a class's input has is given", () {
      // `[Act M A]` does not tell Lean its `M`; `A` alone is given.
      final text = lean(
        '${classes}extern act({M: Type}, A: Type, i: Act(M, A), m: M) → '
        'A = act from Foo\n\n'
        'extern toHom({M: Type}, A: Type, i: Act(M, A)) → Hom(A, A) = toHom '
        'from Foo\n\n'
        'theorem t(M: Type, A: Type, i: Act(M, A), m: M): '
        'Holds(toHom{M := M}(A)) ∧ Holds(act(A, m))\n',
      );
      expect(text, contains('@toHom M A _'));
      expect(text, contains('act A m'));
      expect(text, isNot(contains('@act')));
    });

    test('a proof a type only builds on is not told by it', () {
      // `h`'s type has `re` inside another proof, which Lean does not
      // compare: `ofMap`'s `re` is given. `e: Equiv s M` has it itself.
      final text = lean(
        '${classes}extern comp({s: ℕ}, {r: ℕ}, {re: Pair(s, r)}, n: ℕ) → '
        'ℕ = comp from Foo\n\n'
        'extern ofMap({s: ℕ}, {r: ℕ}, {re: Pair(s, r)}, '
        'h: comp{s := s, r := r, re := re}(s) = r) → ℕ = ofMap from Foo\n\n'
        'theorem t(s: ℕ, r: ℕ, re: Pair(s, r), '
        'h: comp{s := s, r := r, re := re}(s) = r): '
        'Holds(ofMap{s := s, r := r, re := re}(h))\n',
      );
      expect(text, contains('@ofMap s r re h'));
    });
  });

  group('a proof is written with every argument (0.152.0)', () {
    const constants = '''
extern Cont(f: ℕ → ℕ) → Prop = Cont from Foo

extern class Good(n: ℕ) → Prop = Good from Foo

extern Holds({p: Prop}, h: p) → Prop = Holds from Foo

''';

    test('of one implicit function applied to the value of another', () {
      // From `Cont fun n => g (f n)` alone Lean may solve `?g (?f n)` otherwise.
      final text = lean(
        '${constants}extern comp({f: ℕ → ℕ}, {g: ℕ → ℕ}, hg: Cont(g), '
        'hf: Cont(f)) → Cont((λ n: ℕ ↦ g(f(n)))) = comp from Foo\n\n'
        'theorem t(f: ℕ → ℕ, g: ℕ → ℕ, hf: Cont(f), hg: Cont(g)): '
        'Holds(comp(hg, hf))\n',
      );
      expect(text, contains('@comp f g hg hf'));
    });

    test('of an implicit function composed with a known one', () {
      // `Monotone.dual`: Lean would solve `?f` from the composition it meets.
      final text = lean(
        '${constants}extern flip(n: ℕ) → ℕ = flip from Foo\n\n'
        'extern dual({f: ℕ → ℕ}, hf: Cont(f)) → Cont(flip ∘ f) = dual '
        'from Foo\n\n'
        'extern comp({f: ℕ → ℕ}, {g: ℕ → ℕ}, hg: Cont(g), hf: Cont(f)) → '
        'Cont(g ∘ f) = comp from Foo\n\n'
        'theorem t(f: ℕ → ℕ, hf: Cont(f)): '
        'Holds(dual(hf)) ∧ Holds(comp(hf, hf))\n',
      );
      expect(text, contains('@dual f hf'));
      // Both of these are told by the arguments.
      expect(text, contains('(comp hf hf)'));
    });

    test('…but not of one that its explicit arguments tell plainly', () {
      final text = lean(
        '${constants}extern same({f: ℕ → ℕ}, hf: Cont(f)) → Cont(f) = same '
        'from Foo\n\n'
        'theorem t(f: ℕ → ℕ, hf: Cont(f)): Holds(same(hf))\n',
      );
      expect(text, contains('same hf'));
      expect(text, isNot(contains('@same')));
    });

    test('of a constant that takes only implicit arguments', () {
      // Bare, Lean elaborates it before it knows `n`, and its search is stuck.
      final text = lean(
        '${constants}extern good({n: ℕ}, i: Good(n)) → Cont((λ m: ℕ ↦ n)) = '
        'good from Foo\n\n'
        'theorem t(n: ℕ, i: Good(n)): Holds(good{n := n})\n',
      );
      expect(text, contains('@good n _'));
    });
  });

  test('a hypothesis that takes an instance after a hidden argument is `@h` '
      '(0.152.0)', () {
    // Where Lean's own is `∀ {α} [Good α], …`, a bare `h` is read as `fun {α}
    // [_] => h`, which still takes the instance.
    final text = lean('''
extern class Good(n: ℕ) → Prop = Good from Foo

extern Uses(h: ∀ {n: ℕ}: ∀ i: Good(n): n = n) → Prop = Uses from Foo

theorem t(h: ∀ {n: ℕ}: ∀ i: Good(n): n = n): Uses(h)
''');
    expect(text, contains('Uses @h'));
  });

  test("a proof of an unfolding's `∀ ⦃x⦄` is applied with `@`", () {
    // `h a ha`, with every argument, is an error in Lean, which fills `⦃x⦄`.
    expect(
      lean('''
extern Within({α: Type(u)}, s: Set(α), r: α → Prop) → Prop = Within unfolds to ∀ ⦃x: α⦄: x ∈ s → r(x)

extern Holds({p: Prop}, h: p) → Prop = Holds

theorem t(α: Type, s: Set(α), r: α → Prop, h: Within(s, r), a: α, ha: a ∈ s): Holds(h(ha))
'''),
      contains('Holds (@h a ha)'),
    );
  });

  test("and of a definition's (0.135.0)", () {
    expect(
      lean('''
definition Within(α: Type, s: Set(α), r: α → Prop) → Prop: ∀ ⦃x: α⦄: x ∈ s → r(x)

definition Weak(α: Type, s: Set(α), r: α → Prop) → Prop: ∀ x: α: x ∈ s → r(x)

extern Holds({p: Prop}, h: p) → Prop = Holds

theorem t(α: Type, s: Set(α), r: α → Prop, h: Within(α, s, r), k: Weak(α, s, r), a: α, ha: a ∈ s): Holds(h(ha)) ∧ Holds(k(a, ha))
'''),
      allOf(contains('Holds (@h a ha)'), contains('Holds (k a ha)')),
    );
  });

  test('a shadowing variable is primed before it is quoted', () {
    // `«over»'` is no identifier; `over'` is no reserved word.
    final text = lean(
      'theorem t(over: ℕ): ∀ over: ℕ: over = over\n',
      shadows: true,
    );
    expect(text, contains("∀ over' : ℕ, over' = over'"));
    expect(text, contains('(«over» : ℕ)'));
  });

  test('a theorem named by a word of Lean or Mathlib is quoted', () {
    for (final name in ['infix', 'prefix', 'lemma']) {
      expect(
        lean('theorem $name(n ∈ ℕ): n = n\n'),
        contains('theorem «$name»'),
      );
    }
  });
}
