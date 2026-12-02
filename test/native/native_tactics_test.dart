// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/kernel/kernel_env.dart' show DefinitionDecl;
import 'package:prooflang/src/kernel/kernel_expr.dart' as k;
import 'package:prooflang/src/kernel/kernel_name.dart';
import 'package:prooflang/src/native/native_elaborator.dart'
    show NativeUnsupported;
import 'package:prooflang/src/native/native_tactics.dart';
import 'package:test/test.dart';

import 'native_support.dart';

/// `by:` blocks run natively (`NativeTactics`), with the prover fallback
/// off: each proof here comes from the tactics themselves, and the kernel
/// must accept it.
void main() {
  /// Whether theorem `t` of [source] is proved by the tactic block [text]
  /// (and the kernel accepts the proof). With [fallback], goals the
  /// tactics leave go to the prover, as in `build --native`.
  bool runs(
    String source,
    String text, {
    bool mathlib = false,
    bool fallback = false,
  }) {
    final m = NativeModule(source, mathlib: mathlib);
    final (statement, contextCount) = m.statements['t']!;
    final tactics = NativeTactics(m.env, m.prover, fallback: fallback);
    final proof = tactics.prove(statement, contextCount, text, 'M.t');
    if (proof == null) {
      printOnFailure('not run: ${tactics.lastFailure}');
      var s = statement;
      final names = <String>[];
      while (s is k.Pi) {
        names.add('${s.name}');
        s = s.body;
      }
      printOnFailure('binders: $names (context $contextCount)');
      return false;
    }
    expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
    return true;
  }

  group('induction on parameterized and indexed types (0.49.0)', () {
    const families = '''
inductive Vec(α: Type) → ℕ → Type:
    nil → Vec(α, 0)
    cons({n ∈ ℕ}, x ∈ α, xs: Vec(α, n)) → Vec(α, n + 1)

definition length({n ∈ ℕ}, v: Vec(α, n)) → ℕ:
    match v:
        nil ↦ 0
        cons(_, xs) ↦ length(xs) + 1

definition total({n ∈ ℕ}, v: Vec(ℕ, n)) → ℕ:
    match v:
        nil ↦ 0
        cons(x, xs) ↦ x + total(xs)

definition allBelow({n ∈ ℕ}, v: Vec(ℕ, n), b ∈ ℕ) → Prop:
    match v:
        nil ↦ true
        cons(x, xs) ↦ x ≤ b ∧ allBelow(xs, b)

inductive Le(a ∈ ℕ) → ℕ → Prop:
    refl → Le(a, a)
    step(m ∈ ℕ, h: Le(a, m)) → Le(a, m + 1)

inductive Tree(α: Type):
    leaf
    node(l: Tree(α), x ∈ α, r: Tree(α))

definition size(t: Tree(α)) → ℕ:
    match t:
        leaf ↦ 0
        node(l, x, r) ↦ size(l) + size(r) + 1
''';

    /// [runs] with the project's inductive types given to the tactics, as
    /// the native build gives them. With [fallback], the goals the cases
    /// leave (`omega`'s) go to the prover; the induction is the tactics'.
    bool runsOnProject(String theorem, String text, {bool fallback = false}) {
      final m = NativeModule('$families$theorem');
      final (statement, contextCount) = m.statements['t']!;
      final tactics = NativeTactics(
        m.env,
        m.prover,
        fallback: fallback,
        projectInductives: m.elaborator.inductiveNames,
      );
      final proof = tactics.prove(statement, contextCount, text, 'M.t');
      if (proof == null) {
        printOnFailure('not run: ${tactics.lastFailure}');
        return false;
      }
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    test('a vector: its index generalized, `cons`’s implicit `n` unnamed', () {
      expect(
        runsOnProject(
          'theorem t({n ∈ ℕ}, v: Vec(ℕ, n)): length(v) = n',
          'induction v with\n'
              '| nil => rfl\n'
              '| cons x xs ih =>\n'
              '  simp only [length]\n'
              '  rw [ih]',
        ),
        isTrue,
      );
    });

    test('a hypothesis on the vector reverted with it', () {
      expect(
        runsOnProject(
          'theorem t({n ∈ ℕ}, v: Vec(ℕ, n), b ∈ ℕ, h: allBelow(v, b)): '
              'total(v) ≤ n * b',
          'induction v with\n'
              '| nil => simp only [total, Nat.zero_mul, Nat.le_refl]\n'
              '| cons x xs ih =>\n'
              '  simp only [allBelow] at h\n'
              '  have hs := ih h.2\n'
              '  simp only [total, Nat.succ_mul]\n'
              '  omega',
          fallback: true,
        ),
        isTrue,
      );
    });

    test('a rule’s derivation, its parameter kept', () {
      expect(
        runsOnProject(
          'theorem t(a, b ∈ ℕ, h: Le(a, b)): a ≤ b',
          'induction h with\n'
              '| refl => exact Nat.le_refl _\n'
              '| step m _ ih => exact Nat.le_succ_of_le ih',
        ),
        isTrue,
      );
    });

    test('a parameterized tree', () {
      expect(
        runsOnProject(
          'theorem t(t: Tree(ℕ)): size(t) + 0 = size(t)',
          'induction t with\n'
              '| leaf => rfl\n'
              '| node l x r ihl ihr => rfl',
        ),
        isTrue,
      );
    });

    test('a reflexive type: the hypothesis at a limit holds of each child', () {
      final m = NativeModule('''
inductive Ord:
    zero
    succ(o: Ord)
    lim(f: ℕ → Ord)

definition double(o: Ord) → Ord:
    match o:
        zero ↦ zero
        succ(p) ↦ succ(succ(double(p)))
        lim(f) ↦ lim(fun n ↦ double(f(n)))

definition finite(o: Ord) → Prop:
    match o:
        zero ↦ true
        succ(p) ↦ finite(p)
        lim(f) ↦ false

theorem t(o: Ord, h: finite(o)): finite(double(o))
''');
      final (statement, contextCount) = m.statements['t']!;
      final tactics = NativeTactics(
        m.env,
        m.prover,
        fallback: true,
        projectInductives: m.elaborator.inductiveNames,
      );
      final proof = tactics.prove(
        statement,
        contextCount,
        'induction o with\n'
            '| zero => simp only [double, finite]\n'
            '| succ p ih =>\n'
            '  simp only [finite] at h\n'
            '  simp only [double, finite]\n'
            '  exact ih h\n'
            '| lim f ih =>\n'
            '  simp only [finite] at h',
        'M.t',
      );
      expect(proof, isNotNull, reason: '${tactics.lastFailure}');
      expect(m.accepts(statement, proof!), isTrue, reason: 'kernel');
    });

    test('rw unfolds a reflexive call β-reduced, under its binder', () {
      // `double(lim(f))` unfolds to `lim(fun n ↦ …)` with no β-redex left
      // inside (`(fun a ↦ …) n`): both sides unfold to the same term, which
      // `rw`'s syntactic `rfl` closes.
      final m = NativeModule('''
inductive Ord:
    zero
    succ(o: Ord)
    lim(f: ℕ → Ord)

definition double(o: Ord) → Ord:
    match o:
        zero ↦ zero
        succ(p) ↦ succ(succ(double(p)))
        lim(f) ↦ lim(fun n ↦ double(f(n)))

theorem t(f: ℕ → Ord): double(lim(f)) = lim(fun n ↦ double(f(n)))
''');
      final (statement, contextCount) = m.statements['t']!;
      final tactics = NativeTactics(
        m.env,
        m.prover,
        fallback: false,
        projectInductives: m.elaborator.inductiveNames,
      );
      final proof = tactics.prove(
        statement,
        contextCount,
        'rw [double]',
        'M.t',
      );
      expect(proof, isNotNull, reason: '${tactics.lastFailure}');
      expect(m.accepts(statement, proof!), isTrue, reason: 'kernel');
    });

    test('the generalized index is out of the cases’ scope, as in Lean', () {
      // In `cons`, the outer `n` is gone (Lean: unknown identifier): a
      // case naming it does not run.
      expect(
        runsOnProject(
          'theorem t({n ∈ ℕ}, v: Vec(ℕ, n)): length(v) = n',
          'induction v with\n'
              '| nil => rfl\n'
              '| cons x xs ih =>\n'
              '  have hn : n = n := rfl\n'
              '  simp only [length]\n'
              '  rw [ih]',
        ),
        isFalse,
      );
    });

    test('simp only folds back a parameter the body does not use', () {
      expect(
        runsOnProject(
          'definition len(c ∈ ℕ, {n ∈ ℕ}, v: Vec(ℕ, n)) → ℕ:\n'
              '    match v:\n'
              '        nil ↦ 0\n'
              '        cons(_, xs) ↦ len(c, xs) + 1\n'
              'theorem t(c ∈ ℕ, {n ∈ ℕ}, v: Vec(ℕ, n)): len(c, v) = n',
          'induction v with\n'
              '| nil => rfl\n'
              '| cons x xs ih =>\n'
              '  simp only [len]\n'
              '  rw [ih]',
        ),
        isTrue,
      );
    });

    test('an index that is not a variable is refused, as by Lean', () {
      expect(
        runsOnProject(
          'theorem t(v: Vec(ℕ, 1)): length(v) = 1',
          'induction v with\n'
              '| nil => rfl\n'
              '| cons x xs ih => simp only [length]',
        ),
        isFalse,
      );
    });
  });

  group('cases (0.54.0)', () {
    const types = '''
inductive Color:
    red
    green

inductive Vec(α: Type) → ℕ → Type:
    nil → Vec(α, 0)
    cons({n ∈ ℕ}, x ∈ α, xs: Vec(α, n)) → Vec(α, n + 1)
''';

    bool runsCases(String theorem, String text) {
      final m = NativeModule('$types$theorem');
      final (statement, contextCount) = m.statements['t']!;
      final tactics = NativeTactics(
        m.env,
        m.prover,
        fallback: false,
        projectInductives: m.elaborator.inductiveNames,
      );
      final proof = tactics.prove(statement, contextCount, text, 'M.t');
      if (proof == null) {
        printOnFailure('not run: ${tactics.lastFailure}');
        return false;
      }
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    test('at a numeral index: the impossible case is no case', () {
      expect(
        runsCases(
          'theorem t(v: Vec(ℕ, 1)): ∃ x ∈ ℕ: v = cons(x, nil)',
          'cases v with\n'
              '| cons x xs =>\n'
              '  cases xs\n'
              '  exact ⟨x, rfl⟩',
        ),
        isTrue,
      );
    });

    test('a missing alternative is refused, not a crash', () {
      expect(
        runsCases('theorem t(c: Color): c = c', 'cases c with\n| red => rfl'),
        isFalse,
      );
    });

    test('an alternative for an impossible case is refused', () {
      expect(
        runsCases(
          'theorem t(v: Vec(ℕ, 1)): v = v',
          'cases v with\n| cons x xs => rfl\n| nil => rfl',
        ),
        isFalse,
      );
    });

    test('`cases h` on a non-project type still goes to the prover', () {
      expect(
        runs('theorem t(h: false): 1 = 2', 'cases h', fallback: true),
        isTrue,
      );
    });

    test('`match` with constructor patterns is that `cases` (0.55.0)', () {
      expect(
        runsCases(
          'theorem t(c: Color): c = c',
          'match c with\n| .red => rfl\n| .green => rfl',
        ),
        isTrue,
      );
    });

    test('on a parametric mutual type (0.56.0 review)', () {
      final m = NativeModule('''
mutual inductive A(α: Type):
    a0
    a1(x ∈ α, b: B(α))

mutual inductive B(α: Type):
    b0(a: A(α))

theorem t(x: A(ℕ)): x = x
''');
      final (statement, contextCount) = m.statements['t']!;
      final tactics = NativeTactics(
        m.env,
        m.prover,
        fallback: false,
        projectInductives: m.elaborator.inductiveNames,
      );
      final proof = tactics.prove(
        statement,
        contextCount,
        'cases x with\n| a0 => rfl\n| a1 y b => rfl',
        'M.t',
      );
      printOnFailure('not run: ${tactics.lastFailure}');
      expect(proof, isNotNull);
      expect(m.accepts(statement, proof!), isTrue);
    });

    test('every alternative given: one case each', () {
      expect(
        runsCases(
          'theorem t(c: Color): c = c',
          'cases c with\n| red => rfl\n| green => rfl',
        ),
        isTrue,
      );
    });
  });

  group('show through definitions (0.44.0)', () {
    const below = 'definition Below2 → Set(ℝ):\n    {x ∈ ℝ | x * x < 2}\n';

    test('set-builder membership of a definition', () {
      expect(
        runs(
          '${below}theorem t: (0 : ℝ) ∈ Below2',
          'show (0 : ℝ) * 0 < 2\nnorm_num',
          mathlib: true,
          fallback: true,
        ),
        isTrue,
      );
    });

    test('nested in a have', () {
      expect(
        runs(
          '${below}theorem t: (0 : ℝ) ∈ Below2',
          'have h0mem : (0 : ℝ) ∈ Below2 := by\n'
              '  show (0 : ℝ) * 0 < 2\n'
              '  norm_num\n'
              'exact h0mem',
          mathlib: true,
          fallback: true,
        ),
        isTrue,
      );
    });

    test('a bounded ∀ over a set, its membership unfolded', () {
      expect(
        runs(
          '${below}theorem t: (1 : ℝ) ∈ Below2',
          'have hub : ∀ x ∈ Below2, x * x < 2 := by\n'
              '  intro x hx\n'
              '  exact hx\n'
              'have h1 : (1 : ℝ) * 1 < 2 := by norm_num\n'
              'exact h1',
          mathlib: true,
          fallback: true,
        ),
        isTrue,
      );
    });

    test('a goal that is not definitionally the same: refused', () {
      expect(
        runs(
          '${below}theorem t: (0 : ℝ) ∈ Below2',
          'show (0 : ℝ) * 0 < 3\nnorm_num',
          mathlib: true,
          fallback: true,
        ),
        isFalse,
      );
    });
  });

  group('change, push_neg, set and simp with definitions (0.44.0)', () {
    const below = 'definition Below2 → Set(ℝ):\n    {x ∈ ℝ | x * x < 2}\n';
    const double = 'definition double(n ∈ ℕ) → ℕ:\n    n + n\n';

    test('change the goal, and a hypothesis, through a definition', () {
      expect(
        runs(
          '${below}theorem t(h: (1 : ℝ) ∈ Below2): (1 : ℝ) * 1 < 2',
          'change (1 : ℝ) * 1 < 2 at h\nexact h',
          mathlib: true,
        ),
        isTrue,
      );
      expect(
        runs(
          '${below}theorem t: (1 : ℝ) ∈ Below2',
          'change (1 : ℝ) * 1 < 2\nnorm_num',
          mathlib: true,
          fallback: true,
        ),
        isTrue,
      );
    });

    test('push_neg at a hypothesis', () {
      expect(
        runs(
          'theorem t(f: ℕ → ℕ, h: ¬ ∀ n ∈ ℕ: f(n) ≤ 3): ∃ n ∈ ℕ: 3 < f(n)',
          'push_neg at h\nexact h',
        ),
        isTrue,
      );
    });

    test('push_neg: nested quantifiers at ℝ, and syntactic matching', () {
      // `¬∀ x, ∃ y, x < y` to `∃ x, ∀ y, y ≤ x`: the second pass pushes
      // the negation `Classical.not_forall` brought in.
      expect(
        runs(
          'theorem t(h: ¬ ∀ x ∈ ℝ: ∃ y ∈ ℝ: x < y): ∃ x ∈ ℝ: ∀ y ∈ ℝ: y ≤ x',
          'push_neg at h\nexact h',
          mathlib: true,
        ),
        isTrue,
      );
      // `¬ 3 < f n` becomes `f n ≤ 3` (`Nat.not_lt`), not `Nat.not_le`'s
      // reading of it as `¬ 3 + 1 ≤ f n`: the goal is then `h` itself.
      expect(
        runs(
          'theorem t(f: ℕ → ℕ, h: ∀ n ∈ ℕ: f(n) ≤ 3): ¬ ∃ n ∈ ℕ: 3 < f(n)',
          'push_neg\nintro n\nexact h n',
        ),
        isTrue,
      );
    });

    test('push_neg at the goal', () {
      expect(
        runs(
          'theorem t(f: ℕ → ℕ, h: ∀ n ∈ ℕ: f(n) ≤ 3): ¬ ∃ n ∈ ℕ: 3 < f(n)',
          'push_neg\nexact h',
        ),
        isTrue,
      );
    });

    /// [runs] with the Mathlib snapshot, which holds `push_neg`'s rules
    /// (`Classical.not_imp`, the `ProofLang.Native.Real` ones).
    bool pushes(String source, String text) =>
        runs(source, text, mathlib: true);

    test('push_neg: an arrow before ¬∀', () {
      // `¬(p → q)` is `p ∧ ¬q`, not `∃ _ : p, ¬q`.
      expect(
        pushes(
          'theorem t(p, q: Prop, h: ¬ (p → q)): p',
          'push_neg at h\nexact h.1',
        ),
        isTrue,
      );
    });

    test('push_neg: ≥ and >, at ℕ and ℝ, and ≠', () {
      expect(
        pushes(
          'theorem t(f: ℕ → ℕ, h: ¬ ∀ n ∈ ℕ: f(n) > 3): ∃ n ∈ ℕ: f(n) ≤ 3',
          'push_neg at h\nexact h',
        ),
        isTrue,
      );
      expect(
        pushes(
          'theorem t(x ∈ ℝ, h: ¬ (x ≥ 1)): x < 1',
          'push_neg at h\nexact h',
        ),
        isTrue,
      );
      expect(
        pushes(
          'theorem t(a, b ∈ ℕ, h: ¬ (a ≠ b)): a = b',
          'push_neg at h\nexact h',
        ),
        isTrue,
      );
    });

    test('push_neg: under a binder in the left side of ∧', () {
      expect(
        pushes(
          'theorem t(f: ℕ → ℕ, r: Prop, h: (¬ ∀ n ∈ ℕ: f(n) ≤ 3) ∧ r): '
              '∃ n ∈ ℕ: 3 < f(n)',
          'push_neg at h\nexact h.1',
        ),
        isTrue,
      );
    });

    test('push_neg leaves a goal it did not make True', () {
      // Lean's goal stays `2 + 2 = 4`, for the `norm_num` after: natively,
      // `exact rfl` then closes it (before, `push_neg` had, and `exact`
      // found no goal).
      expect(pushes('theorem t: ¬ (2 + 2 ≠ 4)', 'push_neg\nexact rfl'), isTrue);
    });

    test('rw does not rewrite under a binder; simp only does', () {
      const s =
          'theorem t(f: ℕ → ℕ, h: ∀ n ∈ ℕ: f(n + 0) = 0): ∀ n ∈ ℕ: f(n) = 0';
      // Lean's `rw` cannot abstract `n + 0` under `∀ n`.
      expect(runs(s, 'rw [Nat.add_zero] at h\nexact h'), isFalse);
      expect(runs(s, 'simp only [Nat.add_zero] at h\nexact h'), isTrue);
    });

    test('set a name for a subterm, with its equation', () {
      expect(
        runs(
          'theorem t(a, b ∈ ℕ): (a + b) * 2 = 2 * (a + b)',
          'set s := a + b with hs\nexact Nat.mul_comm s 2',
        ),
        isTrue,
      );
    });

    test('simp only with a definition', () {
      expect(
        runs(
          '${double}theorem t(n ∈ ℕ): double(n) = n + n',
          'simp only [double]',
        ),
        isTrue,
      );
    });
  });

  group('intro and exact', () {
    test('a library lemma applied to introduced variables', () {
      expect(
        runs(
          'theorem t: ∀ a, b ∈ ℕ: a + b = b + a',
          'intro a b\nexact Nat.add_comm a b',
        ),
        isTrue,
      );
    });

    test('hypotheses applied to each other', () {
      expect(
        runs('theorem t(p, q: Prop, hpq: p → q, hp: p): q', 'exact hpq hp'),
        isTrue,
      );
      expect(
        runs(
          'theorem t(p, q: Prop): (p → q) → (¬q → ¬p)',
          'intro hpq hnq hp\nexact hnq (hpq hp)',
        ),
        isTrue,
      );
    });

    test('implicit arguments solved by unification', () {
      // `not_or : ¬(a ∨ b) ↔ ¬a ∧ ¬b`, its `a`, `b` implicit.
      expect(
        runs(
          'theorem t(p, q: Prop): not (p or q) iff (not p and not q)',
          'exact not_or',
        ),
        isTrue,
      );
    });

    test('a higher-order pattern and a universe level', () {
      // `not_exists : (¬∃ x, p x) ↔ ∀ x, ¬p x`: `p` from `p x`, at the
      // universe of `α`.
      expect(
        runs(
          'theorem t(α: Type, p: α → Prop): (¬ ∃ x: α: p(x)) ↔ ∀ x: α: ¬p(x)',
          'exact not_exists',
        ),
        isTrue,
      );
    });

    test('dot notation and anonymous constructors', () {
      expect(
        runs('theorem t(a, b ∈ ℕ, h: a = b): b = a', 'exact h.symm'),
        isTrue,
      );
      expect(
        runs('theorem t(p, q: Prop, hp: p, hq: q): p ∧ q', 'exact ⟨hp, hq⟩'),
        isTrue,
      );
      expect(runs('theorem t: ∃ n ∈ ℕ: n = 2', 'exact ⟨2, rfl⟩'), isTrue);
    });

    test('a wrong term is not a proof', () {
      expect(runs('theorem t(a, b ∈ ℕ, h: a = b): b = a', 'exact h'), isFalse);
    });
  });

  group('other tactics', () {
    test('apply leaves the premises as goals', () {
      expect(
        runs(
          'theorem t(p, q: Prop, hpq: p → q, hp: p): q',
          'apply hpq\nexact hp',
        ),
        isTrue,
      );
    });

    test('constructor, then each field', () {
      expect(
        runs(
          'theorem t(p, q: Prop, hp: p, hq: q): p ∧ q',
          'constructor\nexact hp\nexact hq',
        ),
        isTrue,
      );
    });

    test('rfl, assumption and by_contra', () {
      expect(runs('theorem t(n ∈ ℕ): n + 0 = n', 'rfl'), isTrue);
      expect(runs('theorem t(p: Prop, hp: p): p', 'assumption'), isTrue);
      expect(
        runs(
          'theorem t(p: Prop): ¬¬p → p',
          'intro h\nby_contra hn\nexact h hn',
        ),
        isTrue,
      );
    });

    test('induction with cases', () {
      expect(
        runs('theorem t(n ∈ ℕ): 0 + n = n', '''
induction n with
| zero => rfl
| succ k ih => exact congrArg Nat.succ ih'''),
        isTrue,
      );
    });

    test('unfold, then an ℝ fact by its Mathlib name', () {
      // `mul_self_nonneg` resolves to the ℝ fact of `NativeReal.lean`.
      expect(
        runs(
          '''
definition Square(x ∈ ℝ) → ℝ:
    x * x

theorem t: ∀ x ∈ ℝ: Square(x) ≥ 0
''',
          'intro x\nunfold Square\nexact mul_self_nonneg x',
          mathlib: true,
        ),
        isTrue,
      );
    });

    test('a tactic outside the subset, without the prover, fails', () {
      expect(runs('theorem t(n ∈ ℕ): n + 0 = n', 'simp'), isFalse);
    });
  });

  group('sets (the Mathlib snapshot)', () {
    // One snapshot load per call: kept to a few.
    test('Set lemmas applied by unification', () {
      expect(
        runs(
          'theorem t(α: Type, A, B, C: Set(α), hab: A ⊆ B, hbc: B ⊆ C): '
              'A ⊆ C',
          'exact Set.Subset.trans hab hbc',
          mathlib: true,
        ),
        isTrue,
      );
    });

    test('membership of a set-builder set, by its predicate', () {
      expect(
        runs(
          '''
definition Evens → Set(ℕ):
    {n ∈ ℕ | ∃ k ∈ ℕ: n = 2 * k}

theorem t: 6 ∈ Evens
''',
          'exact ⟨3, rfl⟩',
          mathlib: true,
        ),
        isTrue,
      );
    });
  });

  group('type classes (the Mathlib snapshot)', () {
    const group = '''
theorem t:
    given:
        G: Type
        inst: Group(G)
''';

    test('a lemma\'s instance argument, synthesized from the context', () {
      // `inv_inv : [InvolutiveInv G] …`, from `inst : Group G`.
      expect(
        runs(
          '$group        a: G\n    prove:\n        inv(inv(a)) = a\n',
          'exact inv_inv a',
          mathlib: true,
        ),
        isTrue,
      );
    });

    test('a rule\'s instance, synthesized once matching fixes it', () {
      // `mul_one`'s `[MulOneClass ?M]`, open until `?M := G`; `1 : G`.
      expect(
        runs(
          '$group        e: G\n        h: ∀ a ∈ G: e * a = a\n'
              '    prove:\n        e = 1\n',
          'have := h 1\nsimp only [mul_one] at this\nexact this',
          mathlib: true,
        ),
        isTrue,
      );
    });

    test('unfold at every hypothesis', () {
      expect(
        runs(
          '''
definition Disjoint(α: Type, A, B: Set(α)) → Prop:
    A ∩ B = {}

theorem t:
    given:
        α: Type
        A, B: Set(α)
        h: Disjoint(α, A, B)
    prove:
        Disjoint(α, B, A)
''',
          'unfold Disjoint at *\nrwa [Set.inter_comm]',
          mathlib: true,
        ),
        isTrue,
      );
    });
  });

  group('finite sets, congruences and calc (0.21.0)', () {
    test('calc: a congruence, then an equation (`Eq.subst`)', () {
      expect(
        runs(
          'theorem t(n, a, b, c ∈ ℕ, h1: a % n = b % n, h2: b = c): '
              'ModEq(n, a, c)',
          'calc a ≡ b [MOD n] := h1\n  _ = c := h2',
          mathlib: true,
        ),
        isTrue,
      );
    });

    test('calc: two congruences (their transitivity), a step by a block', () {
      expect(
        runs(
          'theorem t(n, a, b, c ∈ ℕ, h1: ModEq(n, a, b), h2: ModEq(n, b, c)): '
              'ModEq(n, a, c)',
          'calc a ≡ b [MOD n] := h1\n'
              '  _ ≡ c [MOD n] := by\n'
              '    exact h2',
          mathlib: true,
        ),
        isTrue,
      );
    });

    test('calc: a chain that does not reach the goal fails', () {
      expect(
        runs(
          'theorem t(n, a, b ∈ ℕ, h1: ModEq(n, a, b)): ModEq(n, b, a)',
          'calc a ≡ b [MOD n] := h1',
          mathlib: true,
        ),
        isFalse,
      );
    });

    test('conv_lhs / conv_rhs rewrite one side only', () {
      const source = 'theorem t(a, b ∈ ℕ, h: a = b): a + b = b + b';
      expect(runs(source, 'conv_lhs => rw [h]'), isTrue);
      // The right side has no `a`: nothing to rewrite there.
      expect(runs(source, 'conv_rhs => rw [h]'), isFalse);
    });

    test('rw with a definition\'s name unfolds it', () {
      expect(
        runs(
          'definition Double(n ∈ ℕ) → ℕ:\n    n + n\n\n'
              'theorem t(n ∈ ℕ): Double(n) = n + n',
          'rw [Double]',
        ),
        isTrue,
      );
    });

    test('a `fun` argument waits for the expected type', () {
      // `Or.elim`'s `a → ?c`: open until the goal fixes `?c := p ∧ p`,
      // which the body's `⟨hp, hp⟩` needs to elaborate at all.
      expect(
        runs(
          'theorem t(p: Prop, h: p ∨ p): p ∧ p',
          'exact Or.elim h (fun hp => ⟨hp, hp⟩) (fun hp => ⟨hp, hp⟩)',
        ),
        isTrue,
      );
    });

    test('a numeric projection of a parenthesised term', () {
      expect(
        runs('theorem t(p, q: Prop, h: p ∧ q): q', 'exact (id h).2'),
        isTrue,
      );
    });

    test('membership in a filtered finite set, simplified', () {
      expect(
        runs(
          '''
definition Small(n ∈ ℕ) → Finset(ℕ):
    {r ∈ range(n) | gcd(n, r) = 1}

theorem t(n, r ∈ ℕ, hr: r ∈ Small(n)): r < n
''',
          'simp only [Small, Finset.mem_filter, Finset.mem_range] at hr\n'
              'exact hr.1',
          mathlib: true,
        ),
        isTrue,
      );
    });

    test('a filter and membership elaborate as Lean writes them', () {
      final m = NativeModule('''
definition Small(n ∈ ℕ) → Finset(ℕ):
    {r ∈ range(n) | gcd(n, r) = 1}

theorem t(n, r ∈ ℕ, hr: r ∈ Small(n)): r < n
''', mathlib: true);
      final small = m.env[KName.parse('M.Small')]! as DefinitionDecl;
      // `gcd n r = 1` decided as Lean's instance search does, through
      // `Nat.Coprime` (reducible): `Nat.instDecidableCoprime`.
      expect(
        k.mentionsConst(small.value, KName.parse('Nat.instDecidableCoprime')),
        isTrue,
      );
      final (statement, _) = m.statements['t']!;
      expect(
        k.mentionsConst(statement, KName.parse('SetLike.instMembership')),
        isTrue,
      );
    });

    test('a filter by a predicate with no decision is outside', () {
      // `Prime` here is the project's own (no `Decidable` instance known).
      expect(
        () => NativeModule('''
definition IsPrime(p ∈ ℕ) → Prop:
    p ≥ 2 ∧ ∀ d ∈ ℕ: d ∣ p → d = 1 ∨ d = p

definition Primes(n ∈ ℕ) → Finset(ℕ):
    {r ∈ range(n) | IsPrime(r)}

theorem t(n ∈ ℕ): card(Primes(n)) ≤ n
''', mathlib: true),
        throwsA(isA<NativeUnsupported>()),
      );
    });

    test('an instance Lean might take is not overruled (review fixes)', () {
      // A local `DecidableEq ℕ`: Lean's image would use it, the native one
      // writes `instDecidableEqNat`.
      expect(
        () => NativeModule('''
theorem t(inst: DecidableEq(ℕ), s: Finset(ℕ)):
    {x * 2 | x ∈ s} = {x * 2 | x ∈ s}
''', mathlib: true),
        throwsA(isA<NativeUnsupported>()),
      );
      // Two local monoids at the product's values (not its elements'
      // type, ℕ): Lean takes the latest.
      expect(
        () => NativeModule('''
theorem t(M: Type, i1: CommMonoid(M), i2: CommMonoid(M), s: Finset(ℕ),
        f: ℕ → M):
    (∏ x ∈ s: f(x)) = ∏ x ∈ s: f(x)
''', mathlib: true),
        throwsA(isA<NativeUnsupported>()),
      );
    });

    test('have: a term fills the stated type\'s holes', () {
      expect(
        runs(
          'theorem t(n ∈ ℕ): n ∣ n',
          'have h : _ ∣ n := Nat.dvd_refl n\nexact h',
        ),
        isTrue,
      );
    });

    test('calc: a step that does not continue the chain fails', () {
      // `_ * 2` after `a = b` starts at `b * 2`, not where the chain is.
      expect(
        runs(
          'theorem t(a, b, c ∈ ℕ, h1: a = b, h2: b * 2 = c): a = c',
          'calc a = b := h1\n  _ * 2 = c := h2',
        ),
        isFalse,
      );
    });

    test('conv_rhs keeps the left side, even from a bare pattern', () {
      // `← Nat.add_zero` matches any term: the right side only, as Lean.
      expect(
        runs(
          'theorem t(x, y ∈ ℕ, h: x = y + 0): x = y',
          'conv_rhs => rw [← Nat.add_zero y]\nexact h',
        ),
        isTrue,
      );
    });

    test('a calc step whose block holds a nested calc', () {
      expect(
        runs(
          'theorem t(a, b, c, d ∈ ℕ, h1: a = b, h2: b = d, h3: d = c): a = c',
          'calc a = b := h1\n'
              '  _ = c := by\n'
              '    calc b = d := h2\n'
              '      _ = c := h3',
        ),
        isTrue,
      );
    });

    test('a big operator in a term, through its instance', () {
      // `∏ r ∈ s, a` as `Finset.prod s (λ r, a)`, `CommMonoid ℕ` resolved.
      expect(
        runs(
          'theorem t(n, a ∈ ℕ): (∏ r ∈ range(n): a) = a ^ card(range(n))',
          'have h : ∏ r ∈ Finset.range n, a = a ^ (Finset.range n).card := '
              'Finset.prod_const a\n'
              'exact h',
          mathlib: true,
        ),
        isTrue,
      );
    });
  });

  group('rintro, obtain and arithmetic terms', () {
    test('destructuring ∧ and ∃, and rfl substitution', () {
      expect(
        runs('theorem t(p, q: Prop): p ∧ q → q', 'rintro ⟨hp, hq⟩\nexact hq'),
        isTrue,
      );
      // `m = 2 * a` substituted: the goal becomes `∃ k, 2 * a = 2 * k`.
      expect(
        runs(
          'theorem t: ∀ m ∈ ℕ: (∃ a ∈ ℕ: m = 2 * a) → ∃ k ∈ ℕ: m = 2 * k',
          'rintro m ⟨a, rfl⟩\nexact ⟨a, rfl⟩',
        ),
        isTrue,
      );
      expect(
        runs(
          'theorem t(p, q: Prop, h: p ∧ q): p',
          'obtain ⟨hp, _⟩ := h\nexact hp',
        ),
        isTrue,
      );
    });

    test('infix arithmetic in terms', () {
      expect(
        runs(
          'theorem t(a, b ∈ ℕ): ∃ k ∈ ℕ: k = a + b * 2',
          'exact ⟨a + b * 2, rfl⟩',
        ),
        isTrue,
      );
      // At ℝ, the numeral is ℝ's (as the native elaborator writes it).
      expect(
        runs(
          'theorem t(x ∈ ℝ): ∃ y ∈ ℝ: y = x * 2',
          'exact ⟨x * 2, rfl⟩',
          mathlib: true,
        ),
        isTrue,
      );
    });

    test('obtain with alternatives makes a goal per case', () {
      // `h | h` on `p ∨ q`: two goals, closed in order.
      expect(
        runs(
          'theorem t(p, q: Prop, h: p ∨ q): q ∨ p',
          'obtain hp | hq := h\nexact Or.inr hp\nexact Or.inl hq',
        ),
        isTrue,
      );
      // An ascription (since 0.32.0): the term at the stated type.
      expect(
        runs(
          'theorem t(p: Prop, h: p ∧ p): p',
          'obtain ⟨a, b⟩ : p ∧ p := h\nexact a',
        ),
        isTrue,
      );
    });
  });

  group('have, show, refine, bullets, by_cases, subst', () {
    test('have (named, `this`, `:= by`) and show', () {
      const source = 'theorem t(p, q: Prop, hp: p, hpq: p → q): q';
      expect(runs(source, 'have h : q := hpq hp\nexact h'), isTrue);
      expect(runs(source, 'have := hpq hp\nexact this'), isTrue);
      expect(runs(source, 'have h : q := by\n  exact hpq hp\nexact h'), isTrue);
      expect(runs(source, 'show q\nexact hpq hp'), isTrue);
    });

    test('refine with ?_ holes, and bullets', () {
      expect(
        runs(
          'theorem t(p, q: Prop, hp: p, hq: q): p ∧ q',
          'refine ⟨?_, hq⟩\nexact hp',
        ),
        isTrue,
      );
      expect(
        runs(
          'theorem t(p: Prop): p ∨ ¬p',
          'by_cases h : p\n· exact Or.inl h\n· exact Or.inr h',
        ),
        isTrue,
      );
    });

    test('subst rewrites the other hypotheses too', () {
      expect(
        runs(
          'theorem t(a, b ∈ ℕ, h: a = b, hb: b = 3): a = 3',
          'subst h\nexact hb',
        ),
        isTrue,
      );
    });
  });

  group('rw and simp only', () {
    const source = 'theorem t(a, b ∈ ℕ, h: a = b, h2: a = 3): b = 3';

    test('rw at the goal (then rfl), at a hypothesis, rwa, ←', () {
      // `rw` closes a goal whose sides are the same.
      expect(
        runs('theorem t(a, b ∈ ℕ, h: a = b, c ∈ ℕ): a + c = b + c', 'rw [h]'),
        isTrue,
      );
      // Not one only unfolding closes (`b + 0 = b`), as Lean's
      // reducible `rfl`: the next tactic is meant for it. `rewrite`
      // never closes.
      expect(
        runs('theorem t(a, b ∈ ℕ, h: a = b): a + 0 = b', 'rw [h]\nrfl'),
        isTrue,
      );
      expect(
        runs(
          'theorem t(a, b ∈ ℕ, h: a = b, c ∈ ℕ): a + c = b + c',
          'rewrite [h]\nrfl',
        ),
        isTrue,
      );
      expect(runs(source, 'rw [h] at h2\nexact h2'), isTrue);
      expect(runs(source, 'rwa [h] at h2'), isTrue);
      expect(runs(source, 'rw [← h]\nexact h2'), isTrue);
    });

    test('simp only unfolds definitions; simpa', () {
      const double = '''
definition double(n ∈ ℕ) → ℕ:
    n + n
''';
      expect(
        runs(
          '${double}theorem t(n ∈ ℕ): double(n) = n + n',
          'simp only [double]',
        ),
        isTrue,
      );
      expect(
        runs(
          '${double}theorem t(n ∈ ℕ, h: double(n) = 4): n + n = 4',
          'simpa [double] using h',
        ),
        isTrue,
      );
    });

    test('a rule rewrites under binders, through funext', () {
      // `∀ p, P p ↔ Q p` rewrites `P p` under `∃ p`.
      expect(
        runs('''
definition P(p ∈ ℕ) → Prop:
    p ≥ 2

definition Q(p ∈ ℕ) → Prop:
    2 ≤ p

theorem t(m ∈ ℕ, e: ∀ p ∈ ℕ: P(p) ↔ Q(p), h: ∃ p ∈ ℕ: Q(p) ∧ p ∣ m):
    ∃ p ∈ ℕ: P(p) ∧ p ∣ m
''', 'simp only [e]\nexact h'),
        isTrue,
      );
    });
  });

  group('Lean terms', () {
    test('propositions with inferred binders, ¬, ∣ and fun', () {
      expect(
        runs(
          'theorem t(m ∈ ℕ, h: ¬ ∀ d ∈ ℕ: d ∣ m): ∃ d ∈ ℕ: ¬ d ∣ m',
          'have h2 : ¬ ∀ d, d ∣ m := h\n'
              'rw [Classical.not_forall] at h2\nexact h2',
        ),
        isTrue,
      );
      expect(runs('theorem t(p: Prop): p → p', 'exact fun h => h'), isTrue);
    });

    test('dot notation on constants and terms, and @', () {
      const source = 'theorem t(p, q: Prop, h: ¬ (p ∨ q)): ¬ p ∧ ¬ q';
      expect(runs(source, 'exact not_or.mp h'), isTrue);
      expect(runs(source, 'exact (not_or).mp h'), isTrue);
      expect(
        runs('theorem t(p, q: Prop, hp: p): p ∨ q', 'exact @Or.inl p q hp'),
        isTrue,
      );
    });
  });

  group('induction, generalized and by an eliminator', () {
    test('a hypothesis on the variable is generalized', () {
      // `h : d ≤ n` reverted, then introduced again in each case.
      expect(
        runs(
          'theorem t(d, n ∈ ℕ, h: d ≤ n): d ≤ n + 0',
          'induction n with\n| zero => exact h\n| succ k ih => exact h',
        ),
        isTrue,
      );
    });

    test('using Nat.strongRecOn', () {
      expect(
        runs(
          'theorem t(n ∈ ℕ): n = n',
          'induction n using Nat.strongRecOn with\n| ind n ih => rfl',
        ),
        isTrue,
      );
    });
  });

  group('review fixes (0.19.0)', () {
    test('⟨rfl, h⟩: the later component sees the substitution', () {
      expect(
        runs(
          'theorem t(x ∈ ℕ, h: x = 5 ∧ x > 3): 5 > 3',
          'obtain ⟨rfl, hx⟩ := h\nexact hx',
        ),
        isTrue,
      );
    });

    test('apply runs a postponed `by`', () {
      expect(
        runs(
          'theorem t(a, b ∈ ℕ, h: a ≤ b): a ≤ b + 1',
          'apply Nat.le_trans h (by omega)',
          fallback: true,
        ),
        isTrue,
      );
    });

    test('rw finds an instance under a binder that uses its variable', () {
      expect(
        runs(
          'theorem t(a ∈ ℕ, h: a = 0): ∀ n ∈ ℕ: n ≤ n + a',
          'rw [h]\nintro n\nexact Nat.le_refl n',
        ),
        isTrue,
      );
    });
  });

  group('the prover behind tactics', () {
    test('a disequality is split (what omega does with ≠)', () {
      expect(
        runs(
          'theorem t(d, m ∈ ℕ, h1: d ≤ m, h2: d ≠ m): d < m',
          'omega',
          fallback: true,
        ),
        isTrue,
      );
    });

    test('a `by` waits until its type is known', () {
      // `Nat.le_trans h ?_`: the middle term from `h`, then `by omega`.
      expect(
        runs(
          'theorem t(a, b ∈ ℕ, h: a ≤ b): a ≤ b + 1',
          'exact Nat.le_trans h (by omega)',
          fallback: true,
        ),
        isTrue,
      );
    });
  });

  group('ring and linarith over ℝ (0.22.0)', () {
    // One module, and so one Mathlib snapshot load (seconds each), for the
    // whole group: each test proves one of its theorems.
    const source = '''
theorem square(a, b ∈ ℝ): (a + b)^2 = a^2 + 2 * a * b + b^2
theorem cube(a, b ∈ ℝ): (a + b)^3 = a^3 + 3 * a^2 * b + 3 * a * b^2 + b^3
theorem difference(a, b ∈ ℝ): (a + b) * (a - b) = a^2 - b^2
theorem negation(a ∈ ℝ): -(-a) - a = 0
theorem false_square(a, b ∈ ℝ): (a + b)^2 = a^2 + b^2
theorem bound(x, y ∈ ℝ, h1: x + y ≤ 10, h2: x - y ≤ 2): x ≤ 6
theorem chain(a, b, c ∈ ℝ, h1: a < b, h2: b ≤ c): a < c + 1
theorem system(x, y ∈ ℝ, h1: x + 2 * y = 4, h2: x - y = 1): x = 2
theorem positive_sum(a, b ∈ ℝ, ha: a > 0, hb: b ≥ 0): a + b > 0
theorem absurd(x ∈ ℝ, h1: x > 1, h2: x < 0): x = 7
theorem unprovable(x, y ∈ ℝ, h: x ≤ y): x ≤ y - 1
theorem am_gm(a, b ∈ ℝ): 2 * a * b ≤ a^2 + b^2
theorem am_gm_four(a, b ∈ ℝ): 4 * a * b ≤ (a + b)^2
theorem product(a, b ∈ ℝ, ha: a > 0, hb: b > 0): a * b > 0
theorem sqrt_bound(x ∈ ℝ): sqrt(x) + 1 > 0
theorem square_plus_one(x ∈ ℝ): x^2 + 1 > 0
''';
    late NativeModule m;
    setUpAll(() => m = NativeModule(source, mathlib: true));

    /// Whether theorem [name] of [source] is proved by [tactic] natively,
    /// the prover behind it, and the kernel accepts the proof.
    bool proves(String name, String tactic) {
      final (statement, contextCount) = m.statements[name]!;
      final tactics = NativeTactics(m.env, m.prover, fallback: true);
      final proof = tactics.prove(statement, contextCount, tactic, 'M.$name');
      if (proof == null) {
        printOnFailure('$name not run: ${tactics.lastFailure}');
        return false;
      }
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    test('ring: the square and the cube of a sum', () {
      expect(proves('square', 'ring'), isTrue);
      expect(proves('cube', 'ring'), isTrue);
    });

    test('ring: subtraction and negation', () {
      expect(proves('difference', 'ring'), isTrue);
      expect(proves('negation', 'ring'), isTrue);
    });

    test('ring: a false identity is not proved', () {
      expect(proves('false_square', 'ring'), isFalse);
    });

    test('linarith: bounds from hypotheses', () {
      expect(proves('bound', 'linarith'), isTrue);
      expect(proves('chain', 'linarith'), isTrue);
    });

    test('linarith: an equation, and ≥ / >', () {
      expect(proves('system', 'linarith'), isTrue);
      expect(proves('positive_sum', 'linarith'), isTrue);
    });

    test('linarith: contradictory hypotheses prove anything', () {
      expect(proves('absurd', 'linarith'), isTrue);
    });

    test('linarith: an unprovable bound is not proved', () {
      expect(proves('unprovable', 'linarith'), isFalse);
    });

    test('nlinarith: two-variable AM–GM, with and without the hint', () {
      expect(proves('am_gm', 'nlinarith [sq_nonneg (a - b)]'), isTrue);
      expect(proves('am_gm_four', 'nlinarith'), isTrue);
    });

    test('nlinarith: a product of hypotheses', () {
      expect(proves('product', 'nlinarith'), isTrue);
    });

    test('a hint is used; since 0.41.0 `√x ≥ 0` needs none', () {
      // Before 0.41.0 `sqrt x` was a bare atom, and only the hint helped.
      // Now `linarith` knows `√t ≥ 0` of each `√t` it sees.
      expect(proves('sqrt_bound', 'linarith [Real.sqrt_nonneg x]'), isTrue);
      expect(proves('sqrt_bound', 'linarith'), isTrue);
    });

    test('a hint that fails part-way does not sink the next', () {
      // The first hint postpones its `by` (at an open type), then fails
      // on an argument of another type; the second must still be used.
      expect(
        proves(
          'sqrt_bound',
          'linarith [Nat.le_trans (by exact no_such_fact) True.intro, '
              'Real.sqrt_nonneg x]',
        ),
        isTrue,
      );
    });

    test('a hint outside the term subset drops only itself', () {
      expect(
        proves('sqrt_bound', 'linarith [‹x›, Real.sqrt_nonneg x]'),
        isTrue,
      );
    });

    test('positivity: a square plus one', () {
      expect(proves('square_plus_one', 'positivity'), isTrue);
    });
  });

  group('`x ^ (k + 1)` at ℝ (0.32.0)', () {
    test('`ring` rewrites it to `x ^ k * x`, by Mathlib\'s `pow_succ`', () {
      // No definitional equality at ℝ: rewritten by the ℝ helper, then a
      // ring identity in the atom `(1 + x) ^ k`.
      expect(
        runs(
          'theorem t(x ∈ ℝ, k ∈ ℕ): (1 + x)^(k + 1) = (1 + x)^k + x * (1 + x)^k',
          'ring',
          mathlib: true,
          fallback: true,
        ),
        isTrue,
      );
    });
  });

  group('sums: push_cast (0.31.0)', () {
    test('`↑(k + 1)` becomes `↑k + 1`, which `linarith` then uses', () {
      expect(
        runs(
          'theorem t(k ∈ ℕ, x ∈ ℝ, h: k * x ≤ 1): (k + 1) * x ≤ 1 + x',
          // The statement casts at the leaves already: `push_cast` finds
          // nothing to move, and must not fail.
          'push_cast\nlinarith',
          mathlib: true,
          fallback: true,
        ),
        isTrue,
      );
    });

    test('a cast of a sum is moved to its leaves, the goal left open', () {
      // `((k + 1 : ℕ) : ℝ)` casts the sum whole, as Lean's `induction`
      // states it. `push_cast` leaves `↑k + 1 = ↑k + 1` open, as Lean's
      // does (checked against Lean 4.36.0), for the `rfl` after it.
      expect(
        runs(
          'theorem t(k ∈ ℕ, x ∈ ℝ): x = x',
          'have h : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by\n'
              '  push_cast\n'
              '  rfl\n'
              'rfl',
          mathlib: true,
        ),
        isTrue,
      );
    });

    test('two different casts of sums: both moved, in rounds', () {
      // Within one round a rule rewrites the instances of its first match
      // only; the next round takes `↑(b + 1)`.
      expect(
        runs(
          'theorem t(a, b ∈ ℕ, x ∈ ℝ): x = x',
          'have h : ((a + 1 : ℕ) : ℝ) + ((b + 1 : ℕ) : ℝ) = '
              '(a : ℝ) + 1 + ((b : ℝ) + 1) := by\n'
              '  push_cast\n'
              '  rfl\n'
              'rfl',
          mathlib: true,
        ),
        isTrue,
      );
    });
  });

  group('derivatives: quotients by a nonzero term (0.29.0)', () {
    const source = '''
theorem zeroed(c, d, e ∈ ℝ, he: e > 0): |(c - c) / d - 0| < e
theorem selfdiv(x, a, e ∈ ℝ, he: e > 0, hne: x - a ≠ 0): |(x - a) / (x - a) - 1| < e
theorem cleared(m, x, a ∈ ℝ, hne: x - a ≠ 0): (m * x - m * a) / (x - a) = m
theorem flipped(m, x, a ∈ ℝ, hne: x - a ≠ 0): m = (m * x - m * a) / (x - a)
theorem split(u, v, d ∈ ℝ): (u - v) / d = u / d - v / d
theorem halves(u, d ∈ ℝ): (u + u) / d = 2 * (u / d)
theorem defined(f, k: ℝ → ℝ, c, x, a ∈ ℝ, hk: ∀ y ∈ ℝ: k(y) = c * f(y)): (k(x) - k(a)) / (x - a) = c * ((f(x) - f(a)) / (x - a))
theorem chained(f, k: ℝ → ℝ, x ∈ ℝ, hf: ∀ y ∈ ℝ: f(y) = 2 * y, hk: ∀ y ∈ ℝ: k(y) = f(y) + 1): k(x) = 2 * x + 1
theorem nested(u, v, d ∈ ℝ): ((u - v) / d) / 2 = (u / d - v / d) / 2
theorem congruent(r, s, t ∈ ℝ, h: r = s * t): |r| = |s * t|
theorem quotient(f: ℝ → ℝ, m, x, a ∈ ℝ, hne: x - a ≠ 0, diff: f(x) - f(a) = m * (x - a)): (f(x) - f(a)) / (x - a) = m
theorem relevant(c, t, e, p, q, r, s ∈ ℝ, hc: |c| + 1 > 0, ht: t < e / (|c| + 1), h1: p > 0, h2: q > 0, h3: r > 0, h4: s > 0, h5: p < q, h6: r < s): (|c| + 1) * t < (|c| + 1) * (e / (|c| + 1))
''';
    late NativeModule m;
    setUpAll(() => m = NativeModule(source, mathlib: true));

    /// Whether [name] is proved by [tactics] (the prover behind them, with
    /// [fallback]), the kernel accepting the proof.
    bool proves(String name, String tactics, {bool fallback = true}) {
      final (statement, contextCount) = m.statements[name]!;
      final run = NativeTactics(m.env, m.prover, fallback: fallback);
      final proof = run.prove(statement, contextCount, tactics, 'M.$name');
      if (proof == null) {
        printOnFailure('$name not run: ${run.lastFailure}');
        return false;
      }
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    /// Whether the prover alone proves [name], the kernel accepting it.
    bool prover(String name) {
      final (statement, _) = m.statements[name]!;
      final proof = m.prover.prove(statement);
      if (proof == null) return false;
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    test('rw with zero_div and div_self, at ℝ', () {
      // No prover: the rewrites themselves leave `0 < e`.
      expect(
        proves(
          'zeroed',
          'rw [sub_self, zero_div, sub_zero, abs_zero]\nexact he',
          fallback: false,
        ),
        isTrue,
      );
      expect(
        proves(
          'selfdiv',
          'rw [div_self hne, sub_self, abs_zero]\nexact he',
          fallback: false,
        ),
        isTrue,
      );
    });

    test('field_simp clears a nonzero denominator for ring', () {
      // `ring` is the prover's (a finishing tactic), so the fallback is on.
      expect(proves('cleared', 'field_simp\nring'), isTrue);
      expect(proves('flipped', 'field_simp; ring'), isTrue);
    });

    test('ring reads p / d as p * d⁻¹', () {
      expect(proves('split', 'ring', fallback: false), isFalse);
      expect(proves('split', 'ring'), isTrue);
      expect(proves('halves', 'ring'), isTrue);
    });

    test('the prover rewrites a function by its defining equation', () {
      expect(prover('defined'), isTrue);
      // `hk` brings in `f`, which `hf` (earlier in the context) defines.
      expect(prover('chained'), isTrue);
    });

    test('a numeral denominator keeps its numerator rewritten', () {
      expect(proves('nested', 'ring'), isTrue);
    });

    test('a congruence from a hypothesis', () {
      expect(prover('congruent'), isTrue);
    });

    test('a quotient cleared, then linear arithmetic', () {
      expect(prover('quotient'), isTrue);
    });

    test('the products are of the facts about the goal\'s atoms', () {
      // Eight inequalities: `hc` and `ht`, the ones the product needs, are
      // not the latest six.
      expect(prover('relevant'), isTrue);
    });
  });

  group('continuity: min, |p · q|, quotients, `by …; t` (0.27.0)', () {
    // One module (one Mathlib snapshot load) for the group.
    const source = '''
theorem rewritten(f: ℝ → ℝ, m, b, a, x ∈ ℝ, h: ∀ y ∈ ℝ: f(y) = m * y + b): f(x) - f(a) = m * (x - a)
theorem below_min(d₁, d₂, x ∈ ℝ, h: x < min(d₁, d₂)): x < d₁
theorem positive_min(d₁, d₂ ∈ ℝ, h₁: d₁ > 0, h₂: d₂ > 0): min(d₁, d₂) > 0
theorem product(m, t ∈ ℝ): |m * t| = |m| * |t|
theorem cancel(m, e ∈ ℝ): (|m| + 1) * (e / (|m| + 1)) = e
theorem scaled(m, x, e, k, j ∈ ℝ, hk: k = 2, hj: j = 3, hm: |m| + 1 > 0, hx: x < e / (|m| + 1)): (|m| + 1) * x < (|m| + 1) * (e / (|m| + 1))
theorem squared(a ∈ ℝ, h: a = 2): a * a = 4
theorem cast(n ∈ ℕ, h: (n: ℝ) > 5): (n: ℝ) > 3
''';
    late NativeModule m;
    setUpAll(() => m = NativeModule(source, mathlib: true));

    /// Whether theorem [name] is proved by [tactics] natively (the prover
    /// behind them), the kernel accepting the proof.
    bool proves(String name, String tactics) {
      final (statement, contextCount) = m.statements[name]!;
      final run = NativeTactics(m.env, m.prover, fallback: true);
      final proof = run.prove(statement, contextCount, tactics, 'M.$name');
      if (proof == null) {
        printOnFailure('$name not run: ${run.lastFailure}');
        return false;
      }
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    test('a `by` term takes the rest of its line, `;` included', () {
      // `ring` is the `have`'s, not a step of the block after it.
      expect(
        proves(
          'rewritten',
          'have e : f x - f a = m * (x - a) := by rw [h x, h a]; ring\n'
              'exact e',
        ),
        isTrue,
      );
    });

    test('linarith: min bounds both, |p · q| = |p| · |q|', () {
      expect(proves('below_min', 'linarith'), isTrue);
      expect(proves('product', 'linarith'), isTrue);
    });

    test('a common δ is positive (lt_min)', () {
      expect(proves('positive_min', 'positivity'), isTrue);
    });

    test('a quotient by a non-constant positive term cancels', () {
      // `|m| + 1 > 0` from `|m| ≥ 0`, so `(|m| + 1) · (e / (|m| + 1)) = e`.
      expect(proves('cancel', 'linarith'), isTrue);
    });

    test('equations do not crowd out the products of inequalities', () {
      // Two equations (four facts) besides `hm`, `hx` and the negated
      // goal: the products `hm · hx` still form.
      expect(proves('scaled', 'nlinarith'), isTrue);
    });

    test('an equation is still multiplied when the facts fit', () {
      // `(a - 2)²`-style products of `h`'s halves bound `a · a` both ways.
      expect(proves('squared', 'nlinarith'), isTrue);
    });

    test('a cast is one atom however Lean spells it', () {
      // `Nat.cast n` and `NatCast.natCast n`: distinct heads, the kernel
      // still compares them.
      expect(proves('cast', 'linarith'), isTrue);
      expect(proves('cast', 'have k : (n : ℝ) > 5 := h\nlinarith'), isTrue);
    });

    test('`exact by t; u` keeps `u` inside its `by`', () {
      expect(proves('rewritten', 'exact by rw [h x, h a]; ring'), isTrue);
    });
  });

  group('limits: |x|, casts, max, division (0.23.0)', () {
    // One module (one Mathlib snapshot load) for the group.
    const source = '''
definition Tends(u: ℕ → ℝ, L ∈ ℝ) → Prop:
    ∀ ε ∈ ℝ: ε > 0 → ∃ N ∈ ℕ: ∀ n ∈ ℕ: n ≥ N → |u(n) - L| < ε
theorem constant(u: ℕ → ℝ, c ∈ ℝ, h: ∀ n ∈ ℕ: u(n) = c): Tends(u, c)
theorem half(ε ∈ ℝ, h: ε > 0): ε / 2 > 0
theorem halves(x ∈ ℝ): x / 2 + x / 2 = x
theorem cast(n ∈ ℕ): (n: ℝ) + 1 > 0
theorem quotient(n ∈ ℕ): 1 / ((n: ℝ) + 1) > 0
theorem abs_quotient(n ∈ ℕ): |1 / ((n: ℝ) + 1)| = 1 / ((n: ℝ) + 1)
theorem abs_bound(x, ε ∈ ℝ, h: |x| < ε): x < ε ∧ -ε < x
theorem abs_ring(a, b, x, y ∈ ℝ): |x + y - (a + b)| = |x - a + (y - b)|
theorem mixed(a, x, y ∈ ℝ): x + y - a = x - a + y
theorem casts(m, n ∈ ℕ, h: m ≤ n): (m: ℝ) ≤ n
theorem maximum(a, b ∈ ℕ): ∃ N ∈ ℕ: a ≤ N ∧ b ≤ N
theorem reflexive(x ∈ ℝ): x = x
theorem nested(c ∈ ℝ): (∃ k ∈ ℕ: k = 0) ∧ ∀ ε ∈ ℝ: ε > 0 → c - c < ε
''';
    late NativeModule m;
    setUpAll(() => m = NativeModule(source, mathlib: true));

    /// Whether theorem [name] is proved by [tactics] natively (the prover
    /// behind them), the kernel accepting the proof.
    bool proves(String name, String tactics) {
      final (statement, contextCount) = m.statements[name]!;
      final run = NativeTactics(m.env, m.prover, fallback: true);
      final proof = run.prove(statement, contextCount, tactics, 'M.$name');
      if (proof == null) {
        printOnFailure('$name not run: ${run.lastFailure}');
        return false;
      }
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    test('`refine` with a hole under a `fun`, then Mathlib names at ℝ', () {
      // `?_` under `fun n _`: a goal with `n` and `_` in context. `sub_self`
      // and `abs_zero` resolve to their ℝ facts.
      expect(
        proves(
          'constant',
          'intro ε hε\nrefine ⟨0, fun n _ => ?_⟩\n'
              'rw [h n, sub_self, abs_zero]\nexact hε',
        ),
        isTrue,
      );
    });

    test('linarith: division by a numeral, casts and |x|', () {
      expect(proves('half', 'linarith'), isTrue);
      expect(proves('halves', 'linarith'), isTrue);
      expect(proves('cast', 'positivity'), isTrue);
      expect(proves('abs_bound', 'constructor <;> linarith'), isTrue);
    });

    test('positivity: a quotient (div_pos, its premises by linarith)', () {
      expect(proves('quotient', 'positivity'), isTrue);
    });

    test('ring: under |·|, and sums mixed with differences', () {
      // `x + y - a = x - a + y` overflowed the kernel's stack in 0.22.0
      // (`toPoly` compared unevaluated); now a `Bool` check evaluates it.
      expect(proves('mixed', 'ring'), isTrue);
      expect(proves('abs_ring', 'ring_nf'), isTrue);
    });

    test('terms: an ascription, a cast in a comparison, `max`', () {
      expect(
        proves('casts', 'have h2 : (m : ℝ) ≤ n := Nat.cast_le.mpr h\nexact h2'),
        isTrue,
      );
      // `max` is `Max.max` (`export Max (max)`); the lemmas are ℕ's facts.
      expect(
        proves('maximum', 'exact ⟨max a b, le_max_left a b, le_max_right a b⟩'),
        isTrue,
      );
    });

    test('an ascription puts the casts at the leaves, as Lean does', () {
      // `(n + 1 : ℝ)` is `↑n + 1` (the goal's form), not `↑(n + 1)`.
      expect(
        proves('cast', 'have h : (n + 1 : ℝ) > 0 := by positivity\nexact h'),
        isTrue,
      );
      // `(1 / 2 : ℝ)` is real division: positive. Cast whole, it would be
      // `↑(1 / 2) = ↑0`, and `positivity` could not prove it.
      expect(
        proves('reflexive', 'have h : (1 / 2 : ℝ) > 0 := by positivity\nrfl'),
        isTrue,
      );
    });

    test('a `refine` inside a `refine` keeps the outer holes', () {
      // The inner `refine` (in a `by`) must not clear the outer one's
      // binders: its `?_` under `fun ε hε` is a goal with them.
      expect(
        proves(
          'nested',
          'refine ⟨by refine ⟨0, ?_⟩; rfl, fun ε hε => ?_⟩\nlinarith',
        ),
        isTrue,
      );
    });

    test('rw with an applied rule tries each constant its name denotes', () {
      // Mathlib's `abs_of_pos` (instance arguments) rewrites nothing; its
      // ℝ fact does.
      expect(proves('abs_quotient', 'rw [abs_of_pos (by positivity)]'), isTrue);
    });
  });

  group('the product rule: crowded `linarith` contexts (0.35.0)', () {
    // One module (one Mathlib snapshot load) for the group.
    const source = '''
theorem triangle(s, p, q, r, e ∈ ℝ, same: |s| = |p + q + r|, hp: |p| < e / 3, hq: |q| < e / 3, hr: |r| < e / 3): |s| < e
theorem late(f, g, k: ℝ → ℝ, x, a, d₁, d₂, ε, δ₁, δ₂, δ₃ ∈ ℝ, q: (k(x) - k(a)) / (x - a) - (d₁ * g(a) + f(a) * d₂) = ((f(x) - f(a)) / (x - a) - d₁) * g(x) + d₁ * (g(x) - g(a)) + f(a) * ((g(x) - g(a)) / (x - a) - d₂), hε: ε > 0, p₁: |g(a)| + 1 > 0, p₂: |f(a)| + 1 > 0, p₃: |d₁| + 1 > 0, hδ₁: δ₁ > 0, hδ₂: δ₂ > 0, hδ₃: δ₃ > 0, hx: 0 < |x - a| ∧ |x - a| < min(δ₁, min(δ₂, δ₃)), e₁: |(f(x) - f(a)) / (x - a) - d₁| < ε / 3 / (|g(a)| + 1), e₂: |(g(x) - g(a)) / (x - a) - d₂| < ε / 3 / (|f(a)| + 1), e₃: |g(x) - g(a)| < min(1, ε / 3 / (|d₁| + 1)), gx: |g(x)| ≤ |g(a)| + 1, b₁: |((f(x) - f(a)) / (x - a) - d₁) * g(x)| < ε / 3, b₂: |d₁ * (g(x) - g(a))| < ε / 3, b₃: |f(a) * ((g(x) - g(a)) / (x - a) - d₂)| < ε / 3): |((f(x) - f(a)) / (x - a) - d₁) * g(x) + d₁ * (g(x) - g(a)) + f(a) * ((g(x) - g(a)) / (x - a) - d₂)| < ε
theorem natural(u: ℕ → ℝ, n ∈ ℕ, h: u(n + 1 - 1) ≤ 1): u(n) < 2
theorem ranked(f: ℝ → ℝ, d, a, δ, ε, x ∈ ℝ, hε: ε > 0, p: δ > 0, hd: |d| + 1 > 0, hx: |x - a| < min(δ, ε / (|d| + 1)), m₁: min(δ, ε / (|d| + 1)) ≤ δ, m₂: min(δ, ε / (|d| + 1)) ≤ ε / (|d| + 1), close: |x - a| < δ, b: |f(x) - f(a)| ≤ (|d| + 1) * |x - a|, c: |x - a| < ε / (|d| + 1)): (|d| + 1) * |x - a| < (|d| + 1) * (ε / (|d| + 1))
''';
    late NativeModule m;
    setUpAll(() => m = NativeModule(source, mathlib: true));

    /// Whether the prover alone proves [name], the kernel accepting it.
    bool prover(String name) {
      final (statement, _) = m.statements[name]!;
      final proof = m.prover.prove(statement);
      if (proof == null) return false;
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    test('|p + q + r| splits by the triangle inequality, uncited', () {
      // `|p + q| ≤ |p| + |q|` of each `|p + q|` atom, then of its `|p|`.
      // Behind `same`, splitting `|s| < e` into `-e < s < e` does not reach
      // `p`, `q`, `r`: only the triangle facts bound `|p + q + r|`.
      expect(prover('triangle'), isTrue);
    });

    test('a quotient by a constant past the atom limit still cancels', () {
      // `q`'s quotients and products come first and push `ε / 3` past the
      // atoms `linarith` looks into; `3 · (ε / 3) = ε` must still be known.
      expect(prover('late'), isTrue);
    });

    test('atoms whose arguments differ only at ℕ still reach the kernel', () {
      // `n + 1 - 1` reduces to `n` at ℕ: `u(n + 1 - 1)` and `u(n)` are one
      // atom. The "cannot be equal" rules for `+`, `−` hold at ℝ only (a
      // guard: the prover may also reach it otherwise).
      expect(prover('natural'), isTrue);
    });

    test('the nonlinear round keeps the facts about the goal’s atoms', () {
      // `hd` (one atom, the goal's) beside facts that share one atom and
      // bring another: the product `hd · c` closes it.
      expect(prover('ranked'), isTrue);
    });
  });

  group('field identities over ℝ (0.39.0)', () {
    // One module (one Mathlib snapshot load) for the group.
    const source = '''
theorem halves(x ∈ ℝ): x / 2 + x / 2 = x
theorem nested(e, a ∈ ℝ, ha: a > 0): e / 3 / a * a = e / 3
theorem sum(a, b, x ∈ ℝ, ha: a ≠ 0, hb: b ≠ 0): x / a + x / b = x * (a + b) / (a * b)
theorem product(f, g: ℝ → ℝ, x, a ∈ ℝ, hne: x - a ≠ 0): (f(x) * g(x) - f(a) * g(a)) / (x - a) = (f(x) - f(a)) / (x - a) * g(x) + f(a) * ((g(x) - g(a)) / (x - a))
theorem squared(x ∈ ℝ, hx: x ≠ 0): (1 / x) * (1 / x) * x * x = 1
theorem negative(x, y ∈ ℝ, hy: y < 0): x / y * y = x
theorem power(x, a ∈ ℝ, ha: a ≠ 0): x / a ^ 2 * a ^ 2 = x
theorem cancelled(x, y, a, b ∈ ℝ, hb: b ≠ 0): x / y - x / y + a / b * b = a
theorem wrong(x ∈ ℝ, hx: x ≠ 0): x / x = 2
theorem unknown(x, y ∈ ℝ): x / y * y = x
''';
    late NativeModule m;
    setUpAll(() => m = NativeModule(source, mathlib: true));

    /// Whether the prover alone proves [name], the kernel accepting it.
    bool prover(String name) {
      final (statement, _) = m.statements[name]!;
      final proof = m.prover.prove(statement);
      if (proof == null) return false;
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    test('constant denominators need no hypothesis', () {
      expect(prover('halves'), isTrue);
    });

    test('nested quotients, a positive denominator', () {
      expect(prover('nested'), isTrue);
    });

    test('a product denominator, nonzero from its factors', () {
      expect(prover('sum'), isTrue);
    });

    test('the product rule’s split, over the difference quotient', () {
      expect(prover('product'), isTrue);
    });

    test('a squared inverse', () {
      expect(prover('squared'), isTrue);
    });

    test('a negative denominator', () {
      expect(prover('negative'), isTrue);
    });

    test('a power denominator, nonzero from its base', () {
      expect(prover('power'), isTrue);
    });

    test('an inverse that cancels out needs no nonzero denominator', () {
      // `x / y − x / y`: `y` may be 0, and the identity holds still.
      expect(prover('cancelled'), isTrue);
    });

    test('no field identity, or a denominator not known nonzero: refused', () {
      expect(prover('wrong'), isFalse);
      // `x / 0 * 0 = 0`: false for `y = 0`, `x ≠ 0`.
      expect(prover('unknown'), isFalse);
    });
  });

  group('atoms substituted, and xⁿ ≥ 0 (0.42.0)', () {
    // One module (one Mathlib snapshot load) for the group.
    const source = '''
theorem atomValue(f: ℝ → ℝ, r ∈ ℝ, h: f(0) = 0): (1 - r) * f(0) = 0
theorem squared(f: ℝ → ℝ, x ∈ ℝ, h: f(x) = x + 1): f(x) * f(x) = x * x + 2 * x + 1
theorem flipped(f: ℝ → ℝ, x ∈ ℝ, h: 3 = f(x)): 2 * f(x) = 6
theorem wrongValue(f: ℝ → ℝ, x ∈ ℝ, h: f(x) = 1): f(x) * f(x) = 2
theorem power(r ∈ ℝ, n ∈ ℕ, h: r ≥ 0): r ^ n ≥ 0
theorem quotient(r ∈ ℝ, n ∈ ℕ, h0: r ≥ 0, h1: r < 1): r ^ n / (1 - r) ≥ 0
theorem unsigned(r ∈ ℝ, n ∈ ℕ): r ^ n ≥ 0
theorem chain(f, g: ℝ → ℝ, x, c ∈ ℝ, h2: g(x) = c, h1: f(x) = g(x)): f(x) * f(x) = c * c
theorem big(r ∈ ℝ, h: r ≥ 0): r ^ 20 ≥ 0
''';
    late NativeModule m;
    setUpAll(() => m = NativeModule(source, mathlib: true));

    /// Whether the prover alone proves [name], the kernel accepting it.
    bool prover(String name) {
      final (statement, _) = m.statements[name]!;
      final proof = m.prover.prove(statement);
      if (proof == null) return false;
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    test('an atom’s value substituted, then a ring identity', () {
      // A product with the atom: no linear combination of `h` reaches it.
      expect(prover('atomValue'), isTrue);
      // A power of it: the cofactor `f(x) + x + 1` divides out.
      expect(prover('squared'), isTrue);
      // The value on the left side of the equation.
      expect(prover('flipped'), isTrue);
    });

    test('substitutions in rounds: a value that brings back an atom', () {
      // `g(x) = c` comes first and finds no `g(x)`; `f(x) = g(x)` brings
      // one in, which the next round substitutes.
      expect(prover('chain'), isTrue);
    });

    test('a numeral exponent past the ring’s expansion', () {
      expect(prover('big'), isTrue);
    });

    test('a substitution that leaves a remainder is refused', () {
      expect(prover('wrongValue'), isFalse);
    });

    test('xⁿ ≥ 0 from x ≥ 0, a symbolic exponent', () {
      expect(prover('power'), isTrue);
      expect(prover('quotient'), isTrue);
      // False for `r = −1`, `n = 1`: nothing without `r ≥ 0`.
      expect(prover('unsigned'), isFalse);
    });
  });

  group('sums over range, and casts (0.46.0)', () {
    // One module (one Mathlib snapshot load) for the group.
    const source = '''
theorem empty(r ∈ ℝ): (1 - r) * (∑ k ∈ range(0): r ^ k) = 1 - r ^ 0
theorem succ(f: ℕ → ℝ, m ∈ ℕ): (∑ k ∈ range(m + 1): f(k)) = (∑ k ∈ range(m): f(k)) + f(m)
theorem bound(f: ℕ → ℝ, m ∈ ℕ, h: (∑ k ∈ range(m): f(k)) ≤ 1, hf: f(m) ≤ 2): (∑ k ∈ range(m + 1): f(k)) ≤ 3
theorem notSucc(f: ℕ → ℝ, m ∈ ℕ): (∑ k ∈ range(m + 2): f(k)) = (∑ k ∈ range(m): f(k)) + f(m)
theorem casts(N, n ∈ ℕ, hn: n ≥ N): (N : ℝ) ≤ n
theorem castsStrict(N, n ∈ ℕ, hn: N < n): (N : ℝ) < n
theorem castsWrong(N, n ∈ ℕ, hn: n ≥ N): (n : ℝ) ≤ N
''';
    late NativeModule m;
    setUpAll(() => m = NativeModule(source, mathlib: true));

    /// Whether the prover alone proves [name], the kernel accepting it.
    bool prover(String name) {
      final (statement, _) = m.statements[name]!;
      final proof = m.prover.prove(statement);
      if (proof == null) return false;
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    test('an empty sum substituted, inside a product', () {
      expect(prover('empty'), isTrue);
    });

    test('the last term split off: an equation, and a fact of linarith', () {
      expect(prover('succ'), isTrue);
      expect(prover('bound'), isTrue);
      // Two terms more: not one step of `sum_range_succ`.
      expect(prover('notSucc'), isFalse);
    });

    test('casts of naturals compared as the naturals are', () {
      expect(prover('casts'), isTrue);
      expect(prover('castsStrict'), isTrue);
      expect(prover('castsWrong'), isFalse);
    });
  });

  group('apply premises β-reduced (0.46.0)', () {
    test('a premise ∀ k, ?a(k) ≤ ?b(k) closed by the prover', () {
      // `apply hl` solves `?a := λ k, a(k)`; the premise left to the
      // prover (`simp_all` falls back to it) must read `a(k) ≤ b(k)`.
      expect(
        runs(
          'theorem t(a, b: ℕ → ℝ, hab: ∀ k ∈ ℕ: a(k) ≤ b(k), '
              'hl: ∀ u, v: ℕ → ℝ: (∀ k ∈ ℕ: u(k) ≤ v(k)) → '
              '∀ n ∈ ℕ: (∑ k ∈ range(n): u(k)) ≤ ∑ k ∈ range(n): v(k), n ∈ ℕ): '
              '(∑ k ∈ range(n): a(k)) ≤ ∑ k ∈ range(n): b(k)',
          'apply hl\nsimp_all',
          mathlib: true,
          fallback: true,
        ),
        isTrue,
      );
    });
  });

  group('bounds by the largest term (0.45.0)', () {
    // One module (one Mathlib snapshot load) for the group.
    const source = '''
definition top(u: ℕ → ℝ, n ∈ ℕ) → ℝ:
    match n:
        0 ↦ 0
        k + 1 ↦ max(top(u, k), |u(k)|)
theorem negated(n, N ∈ ℕ, hn: ¬ (n < N)): n ≥ N
theorem negatedLe(n, N ∈ ℕ, hn: ¬ (n ≤ N)): N < n
theorem absurdOne(u: ℕ → ℝ, k ∈ ℕ, h: k < 0): |u(k)| ≤ top(u, 0)
theorem split(k, m ∈ ℕ, h: k < m + 1): k < m ∨ k = m
theorem splitWrong(k, m ∈ ℕ, h: k < m + 2): k < m ∨ k = m
theorem unfoldedMax(u: ℕ → ℝ, k, m ∈ ℕ, step: top(u, m + 1) = max(top(u, m), |u(m)|), below: |u(k)| ≤ top(u, m)): |u(k)| ≤ top(u, m + 1)
theorem substituted(u: ℕ → ℝ, k, m ∈ ℕ, c: k = m, step: top(u, m + 1) = max(top(u, m), |u(m)|)): |u(k)| ≤ top(u, m + 1)
theorem substitutedFirst(u: ℕ → ℝ, k, m, p, q, r, s ∈ ℕ, c: k = m, step: top(u, m + 1) = max(top(u, m), |u(m)|), d: p = q, e: r = s): |u(k)| ≤ top(u, m + 1)
theorem absKept(x ∈ ℝ, h: max(x, -x) ≤ 1): 0 ≤ |x| + 1
''';
    late NativeModule m;
    setUpAll(() => m = NativeModule(source, mathlib: true));

    /// Whether the prover alone proves [name], the kernel accepting it.
    bool prover(String name) {
      final (statement, _) = m.statements[name]!;
      final proof = m.prover.prove(statement);
      if (proof == null) return false;
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    test('a negated comparison over ℕ, as omega reads it', () {
      expect(prover('negated'), isTrue);
      expect(prover('negatedLe'), isTrue);
    });

    test('any goal from one contradictory ℕ fact', () {
      expect(prover('absurdOne'), isTrue);
    });

    test('k < m ∨ k = m from k < m + 1, and not from k < m + 2', () {
      expect(prover('split'), isTrue);
      expect(prover('splitWrong'), isFalse);
    });

    test('max kept as the atom a definition unfolds to', () {
      expect(prover('unfoldedMax'), isTrue);
    });

    test('a variable substituted by its equation', () {
      expect(prover('substituted'), isTrue);
      // Equations of variables the goal does not mention spend nothing of
      // the budget of two.
      expect(prover('substitutedFirst'), isTrue);
    });

    test('an |x| atom keeps its facts when max(x, -x) comes too', () {
      expect(prover('absKept'), isTrue);
    });
  });

  group('apply, whatever order the variables come in (0.45.0)', () {
    const lemma =
        'definition top(u: ℕ → ℝ, n ∈ ℕ) → ℝ:\n'
        '    match n:\n'
        '        0 ↦ 0\n'
        '        k + 1 ↦ max(top(u, k), |u(k)|)\n';
    // The lemma as a hypothesis (the test's environment has only `t`).
    const below = 'hl: ∀ v: ℕ → ℝ: ∀ k, n ∈ ℕ: k < n → |v(k)| ≤ top(v, n)';

    test('`?u ?k` against `u b`, first-order', () {
      // The larger index declared first: before, `apply` failed here and
      // succeeded with `b` first.
      for (final params in ['a, b ∈ ℕ', 'b, a ∈ ℕ']) {
        expect(
          runs(
            '${lemma}theorem t(u: ℕ → ℝ, $params, $below, c: b < a): '
                '|u(b)| ≤ top(u, a)',
            'apply hl\nexact c',
            mathlib: true,
          ),
          isTrue,
          reason: params,
        );
      }
    });
  });

  group('comparisons with quotients (0.43.0)', () {
    // One module (one Mathlib snapshot load) for the group.
    const source = '''
theorem negative(x, e, d ∈ ℝ, hd: d < 0, h: x > e * d): x / d < e
theorem negativeLe(x, e, d ∈ ℝ, hd: d < 0, h: e * d ≤ x): x / d ≤ e
theorem nested(x, e, a, b ∈ ℝ, ha: a > 0, hb: b > 0, h: x < e * a * b): x / a / b < e
theorem product(x, e, a, b ∈ ℝ, ha: a > 0, hb: b > 0, h: x < e * (a * b)): x / (a * b) < e
theorem mixedSigns(x, e, a, b ∈ ℝ, ha: a > 0, hb: b < 0, h: x > e * (a * b)): x / (a * b) < e
theorem both(x, y, e, a, b ∈ ℝ, ha: a > 0, hb: b > 0, h: x * b + y * a < e * (a * b)): x / a + y / b < e
theorem unknown(x, e, d ∈ ℝ, h: x < e * d): x / d < e
theorem wrongWay(x, e, d ∈ ℝ, hd: d < 0, h: x < e * d): x / d < e
''';
    late NativeModule m;
    setUpAll(() => m = NativeModule(source, mathlib: true));

    /// Whether the prover alone proves [name], the kernel accepting it.
    bool prover(String name) {
      final (statement, _) = m.statements[name]!;
      final proof = m.prover.prove(statement);
      if (proof == null) return false;
      expect(m.accepts(statement, proof), isTrue, reason: 'kernel');
      return true;
    }

    test('a negative denominator flips the comparison', () {
      expect(prover('negative'), isTrue);
      expect(prover('negativeLe'), isTrue);
    });

    test('nested and product denominators, of either sign', () {
      expect(prover('nested'), isTrue);
      expect(prover('product'), isTrue);
      expect(prover('mixedSigns'), isTrue);
    });

    test('two quotients, cleared together', () {
      expect(prover('both'), isTrue);
    });

    test('an unknown sign, or the wrong way: refused', () {
      expect(prover('unknown'), isFalse);
      // `x / d > e` for `d < 0` and `x < e · d`: false as stated.
      expect(prover('wrongWay'), isFalse);
    });
  });

  group('as Lean runs them', () {
    test('a universe level only an implicit binder fixes', () {
      // `absurd.{v} {a : Prop} {b : Sort v}`: `?b := q` must fix `?v`.
      expect(
        runs('theorem t(p, q: Prop, hp: p, hn: ¬p): q', 'exact absurd hp hn'),
        isTrue,
      );
      expect(
        runs(
          'theorem t(p, q: Prop, hp: p, hn: ¬p): q',
          'exact False.elim (hn hp)',
        ),
        isTrue,
      );
    });

    test('a goal apply left is seen with its sibling\'s solution', () {
      // `apply Nat.le_trans` leaves `a ≤ ?m` and `?m ≤ c`; `exact hab`
      // fixes `?m := b`, so `assumption` finds `hbc : b ≤ c`.
      expect(
        runs(
          'theorem t(a, b, c ∈ ℕ, hab: a ≤ b, hbc: b ≤ c): a ≤ c',
          'apply Nat.le_trans\nexact hab\nassumption',
        ),
        isTrue,
      );
    });

    test('constructor puts the witness last, and rfl fixes it', () {
      // Lean's order: `?w = 2` first, the witness `w` after; solving the
      // first solves the second.
      expect(runs('theorem t: ∃ n ∈ ℕ: n = 2', 'constructor\nrfl'), isTrue);
    });

    test('by_contra on a negation, and intros', () {
      expect(
        runs(
          'theorem t(p, q: Prop, hpq: q → p, hnp: ¬p): ¬q',
          'by_contra hq\nexact hnp (hpq hq)',
        ),
        isTrue,
      );
      expect(
        runs('theorem t(p, q: Prop): p → q → p', 'intros\nassumption'),
        isTrue,
      );
    });

    test('an unnamed intro shadows nothing', () {
      // `intro` names the introduced `n` inaccessibly (`n✝`): the text's
      // `n` is still the outer hypothesis, a proof of `p`.
      expect(
        runs('theorem t(p: Prop, n: p): ∀ k ∈ ℕ: p', 'intro\nexact n'),
        isTrue,
      );
      // And the introduced one cannot be named: `k` is unknown.
      expect(
        runs('theorem t(p: Prop, n: p): ∀ k ∈ ℕ: k = k', 'intro\nexact rfl'),
        isTrue,
      );
      expect(
        runs('theorem t(p: Prop): ∀ k ∈ ℕ: k = k', 'intro\nexact Eq.refl k'),
        isFalse,
      );
    });

    test('dot notation finds the type as written', () {
      // `h : a ≠ b`: `Ne.symm`, before `Ne` unfolds to a function.
      expect(
        runs('theorem t(a, b ∈ ℕ, h: a ≠ b): b ≠ a', 'exact h.symm'),
        isTrue,
      );
      expect(runs('theorem t(n ∈ ℕ): n ≤ n', 'rfl'), isTrue);
    });

    test('a term or combinator outside the subset goes to the prover', () {
      // Neither fails the block: the prover closes the goal.
      expect(
        runs(
          'theorem t(p: Prop): p → p',
          'exact fun x => x -- the identity',
          fallback: true,
        ),
        isTrue,
      );
      expect(
        runs(
          'theorem t(p, q: Prop, hp: p, hq: q): p ∧ q',
          'constructor <;> assumption',
          fallback: true,
        ),
        isTrue,
      );
    });
  });
}
