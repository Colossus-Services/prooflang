// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:io';

import 'package:prooflang/src/ir/ir_decl.dart';
import 'package:prooflang/src/kernel/kernel_certificate.dart';
import 'package:prooflang/src/kernel/kernel_check.dart';
import 'package:prooflang/src/kernel/kernel_env.dart' as k;
import 'package:prooflang/src/kernel/kernel_expr.dart' as k;
import 'package:prooflang/src/kernel/kernel_name.dart';
import 'package:prooflang/src/kernel/kernel_writer.dart';
import 'package:prooflang/src/native/native_elaborator.dart';
import 'package:prooflang/src/native/native_prover.dart';
import 'package:test/test.dart';

import '../semantics/support.dart';
import 'native_support.dart';

/// Proving without Lean: ProofLang statements elaborated to kernel terms
/// (`NativeElaborator`), proved by `NativeProver`, and the proofs checked
/// by ProofLang's kernel against the `Init` snapshot.
void main() {
  late CheckedCertificate snapshot;
  setUpAll(() {
    snapshot = checkCertificate(
      File('lib/src/native/init_snapshot.plcert').readAsLinesSync(),
    );
  });

  var counter = 0;

  /// The statement of theorem `t` in [source], as a kernel term. With
  /// [prover], [source]'s definitions are compiled natively first (under
  /// fresh names: the snapshot environment is shared by the tests) and
  /// registered as project definitions.
  k.Expr statementOf(String source, {NativeProver? prover}) {
    final c = compileOne(source);
    expectClean(c);
    final m = moduleNamed(c, 'M');
    final elaborator = NativeElaborator();
    if (prover != null) {
      for (final d in m.decls.whereType<IrDefinition>()) {
        final name = KName.parse('native_def_${counter++}');
        final (type, value) = elaborator.definition(d, name);
        Kernel(snapshot.env).add(
          k.DefinitionDecl(
            name,
            const [],
            type,
            value,
            nativeHints(value, snapshot.env),
          ),
        );
        elaborator.constants[d.ref] = name;
        prover.projectDefinitions.add(name);
        if (d.recursive) prover.recursiveDefinitions.add(name);
      }
    }
    final o = m.obligations.single;
    return elaborator.statement(o.context, o.goal);
  }

  /// Proves [source]'s theorem natively; the kernel must then accept it.
  bool provesNatively(
    String source, {
    bool induction = false,
    bool withDefinitions = false,
  }) {
    final prover = NativeProver(snapshot.env);
    final statement = statementOf(
      source,
      prover: withDefinitions ? prover : null,
    );
    final proof = prover.prove(statement, induction: induction);
    if (proof == null) return false;
    Kernel(snapshot.env).add(
      k.TheoremDecl(
        KName.parse('native_${counter++}'),
        const [],
        statement,
        proof,
      ),
    );
    return true;
  }

  group('proved and kernel-checked', () {
    for (final (name, source) in [
      ('rfl by computation', 'theorem t(n ∈ ℕ): n + 0 = n'),
      ('closed arithmetic', 'theorem t: 2 ^ 10 = 1024'),
      ('a closed inequality (decide)', 'theorem t: 7 < 2 ^ 3'),
      ('a closed negation (decide)', 'theorem t: ¬ (2 + 2 = 5)'),
      ('≠ (decide)', 'theorem t: 3 ≠ 4'),
      ('≥ (decide)', 'theorem t: 10 ≥ 3 ∧ 3 > 1'),
      ('a ≤ a', 'theorem t(n ∈ ℕ): n * 2 ≤ n * 2'),
      ('an assumption', 'theorem t(n ∈ ℕ, h: n > 5): n > 5'),
    ]) {
      test(name, () => expect(provesNatively(source), isTrue));
    }

    for (final (name, source) in [
      ('linear: n + n + n = 3 * n', 'theorem t(n ∈ ℕ): n + n + n = 3 * n'),
      ('linear ≤ over atoms', 'theorem t(a, b ∈ ℕ): a * b ≤ a * b + 2 * a'),
      ('linear <', 'theorem t(n ∈ ℕ): n < n + 1'),
      ('linear ≠', 'theorem t(n ∈ ℕ): 2 * n ≠ 2 * n + 1'),
    ]) {
      test(name, () => expect(provesNatively(source), isTrue));
    }

    for (final (name, source) in [
      (
        'ring: (a + b)^2',
        'theorem t(a, b ∈ ℕ): (a + b)^2 = a^2 + 2 * a * b + b^2',
      ),
      ('ring: commutativity', 'theorem t(a, b ∈ ℕ): a * b + 0 = b * a'),
      ('ring: n * (n + 1)', 'theorem t(n ∈ ℕ): n * (n + 1) = n^2 + n'),
      (
        'hypothesis: equation',
        'theorem t(a, b ∈ ℕ, h: a = 2 * b): a + b = 3 * b',
      ),
      (
        'hypothesis: ≤ chain',
        'theorem t(a, b, c ∈ ℕ, h1: a ≤ b, h2: b ≤ c): a ≤ c + 1',
      ),
      ('hypothesis: < scaled', 'theorem t(x ∈ ℕ, h: 0 < x): 1 < 2 * x + 1'),
      (
        'hypothesis: power step',
        'theorem t(k ∈ ℕ, h: k < 2^k): k + 1 < 2^(k + 1)',
      ),
    ]) {
      test(name, () => expect(provesNatively(source), isTrue));
    }

    for (final (name, source) in [
      ('ring: false identity', 'theorem t(a, b ∈ ℕ): (a + b)^2 = a^2 + b^2'),
      ('hypothesis: false', 'theorem t(a, b ∈ ℕ, h: a ≤ b): b ≤ a'),
    ]) {
      test(name, () => expect(provesNatively(source), isFalse));
    }

    test('a variable exponent plus a large literal does not overflow', () {
      // `2^(n + 3000)` once unfolded one successor per unit: a stack
      // overflow that crashed `build --native`. Now one step, then an
      // atom: answered (here: not proved) at once.
      final watch = Stopwatch()..start();
      expect(
        provesNatively('theorem t(n ∈ ℕ): 1 ≤ 2^(n + 3000)', induction: true),
        isFalse,
      );
      expect(provesNatively('theorem t(n ∈ ℕ): 2^(n + 100000) ≥ 1'), isFalse);
      expect(watch.elapsed, lessThan(const Duration(seconds: 10)));
    });

    test('a huge polynomial is given up on, quickly', () {
      // `(a + … + f)^16` has about 20k monomials: polynomial mode stops at
      // its cap instead of expanding it (true, but not proved here).
      final watch = Stopwatch()..start();
      expect(
        provesNatively(
          'theorem t(a, b, c, d, e, f ∈ ℕ, h: a ≤ b): '
          '(a + b + c + d + e + f)^16 ≤ (a + b + c + d + e + f + 1)^16',
        ),
        isFalse,
      );
      expect(watch.elapsed, lessThan(const Duration(seconds: 10)));
    });

    test('an induction step is found among many hypotheses', () {
      // Three equations give six `≤` facts before the induction
      // hypothesis, which must still be tried (it is newest, so first).
      expect(
        provesNatively(
          'theorem t(a, b, c ∈ ℕ, h1: a = 1, h2: b = 2, h3: c = 3, n ∈ ℕ): '
          'n < 2^n',
          induction: true,
        ),
        isTrue,
      );
    });

    test('induction with a hypothesis step: n < 2^n', () {
      expect(
        provesNatively('theorem t(n ∈ ℕ): n < 2^n', induction: true),
        isTrue,
      );
    });

    test('induction with a ring step: Gauss', () {
      expect(
        provesNatively(
          '''
definition s(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        k + 1 ↦ s(k) + (k + 1)

theorem t(n ∈ ℕ): 2 * s(n) = n * (n + 1)
''',
          induction: true,
          withDefinitions: true,
        ),
        isTrue,
      );
    });

    test('induction with a polynomial step: pow2(n + 4) ≥ (n + 4)^2', () {
      expect(
        provesNatively(
          '''
definition pow2(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 1
        k + 1 ↦ 2 * pow2(k)

theorem t(n ∈ ℕ): pow2(n + 4) ≥ (n + 4) ^ 2
''',
          induction: true,
          withDefinitions: true,
        ),
        isTrue,
      );
    });

    test('induction uses the hypotheses before its variable', () {
      // The base case computes to `m = 7`: it needs `h`, bound before `n`
      // (and no closer proves it at the top, where linear arithmetic does
      // not use hypotheses).
      expect(
        provesNatively(
          'theorem t(m ∈ ℕ, h: m = 7, n ∈ ℕ): m + (0 + n) = 7 + n',
          induction: true,
        ),
        isTrue,
      );
    });

    test('induction: 0 + n = n', () {
      expect(
        provesNatively('theorem t(n ∈ ℕ): 0 + n = n', induction: true),
        isTrue,
      );
    });
  });

  /// Compiles [source]'s inductive types and definitions natively, into
  /// a fresh copy of the snapshot (constructor names come from the
  /// source, so tests must not share one), then proves each theorem by
  /// the native prover, induction allowed. Theorem name → proved (and
  /// then accepted by the kernel). With [real], over the ℝ snapshot.
  Map<String, bool> provesEach(String source, {bool mathlib = false}) {
    final m = NativeModule(source, mathlib: mathlib);
    return {
      for (final MapEntry(key: name, value: (statement, _))
          in m.statements.entries)
        name: () {
          final proof = m.prover.prove(statement, induction: true);
          if (proof == null) return false;
          // The kernel must accept it (else the test fails loudly).
          expect(m.accepts(statement, proof), isTrue, reason: name);
          return true;
        }(),
    };
  }

  group('ring identities over ℤ', () {
    test('identities hold, and a false one is not proved', () {
      expect(
        provesEach('''
theorem square_of_sum(x, y ∈ ℤ): (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2
theorem difference_of_squares(x, y ∈ ℤ): (x - y) * (x + y) = x ^ 2 - y ^ 2
theorem negation(x ∈ ℤ): -x * -x = x ^ 2
theorem wrong(x, y ∈ ℤ): (x + y) ^ 2 = x ^ 2 + y ^ 2
'''),
        {
          'square_of_sum': true,
          'difference_of_squares': true,
          'negation': true,
          'wrong': false,
        },
      );
    });
  });

  group('hypotheses applied, bounds on |t| (0.25.0)', () {
    test('a ∀ hypothesis applied; its premises closed or matched', () {
      expect(
        provesEach('''
definition Tends(u: ℕ → ℝ, L ∈ ℝ) → Prop:
    ∀ ε ∈ ℝ: ε > 0 → ∃ N ∈ ℕ: ∀ n ∈ ℕ: n ≥ N → |u(n) - L| < ε
theorem sequence(u: ℕ → ℝ, a ∈ ℝ, N, n ∈ ℕ, hN: ∀ m ∈ ℕ: m ≥ N → u(m) < a, hn: n ≥ N): u(n) < a
theorem maximum(N₁, N₂, n ∈ ℕ, hn: n ≥ max(N₁, N₂)): n ≥ N₁
theorem defined(u: ℕ → ℝ, a, ε ∈ ℝ, hu: Tends(u, a), hε: ε > 0): ∃ N ∈ ℕ: ∀ n ∈ ℕ: n ≥ N → |u(n) - a| < ε / 2
theorem abs_goal(x, c, ε ∈ ℝ, hx: x = c, hε: ε > 0): |x - c| < ε
theorem wrong_point(u: ℕ → ℝ, a ∈ ℝ, N, n ∈ ℕ, hN: ∀ m ∈ ℕ: m ≥ N → u(m) < a): u(n) < a
''', mathlib: true),
        {
          // The sequence at the head (`u m` against `u n`), the premise
          // `n ≥ N` a hypothesis.
          'sequence': true,
          // `le_of_max_le_left` takes `max(N₁, N₂) ≤ n`: `hn`, flipped.
          'maximum': true,
          // `hu` unfolds to its `∀ ε`, instantiated at `ε / 2`, whose
          // premise is by linear arithmetic.
          'defined': true,
          // `|x - c| < ε` as `-ε < x - c` and `x - c < ε`.
          'abs_goal': true,
          // `n ≥ N` is not known: no proof.
          'wrong_point': false,
        },
      );
    });
  });

  group('implications and witnesses (0.21.0)', () {
    test('modus ponens, a case split, a witness; and what does not follow', () {
      expect(
        provesEach('''
theorem chained(p, n ∈ ℕ, small: p ≤ n → p ∣ n + 1, one: p ∣ n + 1 → p = 1):
    p ≤ n → p = 1
theorem split(p, n ∈ ℕ, two: p ≥ 2, chain: p ≤ n → p = 1): p ≥ n
theorem contradiction(p, n ∈ ℕ, one: p = 1, two: p ≥ 2): n = 7
theorem witness(n ∈ ℕ, factor: ∃ p ∈ ℕ: p ≥ 2 ∧ p ∣ n + 1,
        large: ∀ p ∈ ℕ: p ≥ 2 → p ∣ n + 1 → p ≥ n): ∃ p ≥ n: p ≥ 2
theorem long_chain(a, b, c, d, e ∈ ℕ, h4: d ≤ 1 → e = 0, h3: c ≤ 1 → d = 0,
        h2: b ≤ 1 → c = 0, h1: a ≤ 1 → b = 0, ha: a = 0): e = 0
theorem no_split(p, n ∈ ℕ, chain: p ≤ n → p = 1): p ≥ n
theorem no_witness(n ∈ ℕ, factor: ∃ p ∈ ℕ: p ∣ n + 1): ∃ p ≥ n: p ≥ 2
'''),
        {
          'chained': true,
          'split': true,
          // Since 0.45.0 a top-level closer too, as `omega` closes any goal
          // from contradictory hypotheses (before, only a split's branch).
          'contradiction': true,
          'witness': true,
          // Four links (listed last to first): one per round, to the end.
          'long_chain': true,
          // Without `p ≥ 2` the `p ≤ n` branch is not contradictory.
          'no_split': false,
          // True (n + 2 is a witness), but not of the factor, whose `p ≥
          // n` is unknown: no proof. (Induction on `factor` used to build
          // one the kernel rejected: `p ∣ n + 1` unfolds to an `∃`, taken
          // for a recursive field.)
          'no_witness': false,
        },
      );
    });
  });

  group('real numbers (the ℝ snapshot)', () {
    test('ℝ facts by matching, and what they do not give', () {
      // One snapshot load for all (it takes about 3 s to check).
      expect(
        provesEach('''
theorem sq(x ∈ ℝ): 0 ≤ x ^ 2
theorem self_mul(x ∈ ℝ): 0 ≤ x * x
theorem product(x, y ∈ ℝ, hx: 0 ≤ x, hy: 0 ≤ y): 0 ≤ x * y
theorem sum(x, y ∈ ℝ, hx: 0 ≤ x, hy: 0 ≤ y): 0 ≤ x + y
theorem chain(x, y ∈ ℝ, h1: x ≤ y, h2: y ≤ 3): x ≤ 3
theorem refl(x ∈ ℝ): x ≤ x
theorem sum_of_squares(x, y ∈ ℝ): 0 ≤ x ^ 2 + y ^ 2
theorem flipped(x, y ∈ ℝ, hx: x ≥ 0, hy: y ≥ 0): x * y ≥ 0
theorem wrong(x ∈ ℝ): 0 ≤ x
''', mathlib: true),
        {
          'sq': true,
          'self_mul': true,
          'product': true,
          'sum': true,
          'chain': true,
          'refl': true,
          // add_nonneg, its premises closed by sq_nonneg.
          'sum_of_squares': true,
          // `≥` as the lemmas' `≤`, in the goal and in the hypotheses.
          'flipped': true,
          'wrong': false,
        },
      );
    });
  });

  group('integers', () {
    for (final (name, source) in [
      ('closed arithmetic', 'theorem t: (3 : ℤ) - 5 = -2'),
      ('a closed order', 'theorem t: (-3 : ℤ) < 2'),
      ('linear identity', 'theorem t(a, b ∈ ℤ): a - b + b = a'),
      ('negation', 'theorem t(a ∈ ℤ): -(-a) = a'),
      ('linear order', 'theorem t(a ∈ ℤ): a - 1 < a'),
      ('scaled', 'theorem t(a ∈ ℤ): 2 * a - a = a'),
      (
        'from hypotheses (the benchmark obligation)',
        'theorem t(a, b, c ∈ ℤ, h1: a < b, h2: b ≤ c): a < c + 1',
      ),
      ('from an equation', 'theorem t(a, b ∈ ℤ, h: a = b + 3): a - b > 2'),
      ('negative bounds', 'theorem t(x ∈ ℤ, h: x ≥ -5): -x ≤ 5'),
    ]) {
      test(name, () => expect(provesEach(source), {'t': true}));
    }

    for (final (name, source) in [
      ('false: below', 'theorem t(a ∈ ℤ): a < a - 1'),
      ('false: unbounded', 'theorem t(a ∈ ℤ): a ≥ 0'),
      ('false from a hypothesis', 'theorem t(a, b ∈ ℤ, h: a ≤ b): b ≤ a'),
    ]) {
      test(name, () => expect(provesEach(source), {'t': false}));
    }
  });

  group('divisibility and substitution', () {
    for (final (name, source) in [
      ('a quotient', 'theorem t(n ∈ ℕ): 2 ∣ 2 * n'),
      ('a polynomial quotient', 'theorem t(n ∈ ℕ): 3 ∣ 6 * n + 9'),
      ('a variable divisor', 'theorem t(a, b ∈ ℕ): a ∣ a * b + a'),
      (
        'from a divisibility hypothesis (dvd_mul)',
        'theorem t(a, b, c ∈ ℕ, h: a ∣ b): a ∣ b * c',
      ),
      (
        'from a divisibility hypothesis, shifted',
        'theorem t(a, b ∈ ℕ, h: a ∣ b): a ∣ b + 2 * a',
      ),
      (
        'substitution into a product',
        'theorem t(a, b, k ∈ ℕ, h: b = a * k): b * b = a * (k * b)',
      ),
      ('by induction (parity)', 'theorem t(n ∈ ℕ): 2 ∣ n * (n + 1)'),
      ('a closed non-divisibility (decide)', 'theorem t: ¬ (3 ∣ 7)'),
      ('a closed divisibility', 'theorem t: 7 ∣ 91'),
      (
        'a witness past 64 bits',
        'theorem t(n ∈ ℕ): 3 ∣ 30000000000000000000000 * n',
      ),
      (
        'by remainders: 6 ∣ n(n+1)(n+2)',
        'theorem t(n ∈ ℕ): 6 ∣ n * (n + 1) * (n + 2)',
      ),
      (
        'by remainders: 3 ∣ n(n+1)(n+2)',
        'theorem t(n ∈ ℕ): 3 ∣ n * (n + 1) * (n + 2)',
      ),
      (
        'a lemma: Nat.le_of_dvd',
        'theorem t(a, b ∈ ℕ, h: a ∣ b, hb: 0 < b): a ≤ b',
      ),
      (
        'a lemma with a middle term: Nat.dvd_trans',
        'theorem t(a, b, c ∈ ℕ, h1: a ∣ b, h2: b ∣ c): a ∣ c',
      ),
      (
        'a lemma past an unrelated hypothesis (backtracking)',
        'theorem t(a, b, c, x ∈ ℕ, h0: a ∣ x, h1: a ∣ b, h2: b ∣ c): a ∣ c',
      ),
      (
        'a remainder split after another variable',
        'theorem t(m, n ∈ ℕ): 6 ∣ (m + 0) * 0 + n * (n + 1) * (n + 2)',
      ),
    ]) {
      test(name, () => expect(provesEach(source), {'t': true}));
    }

    for (final (name, source) in [
      ('false: odd', 'theorem t(n ∈ ℕ): 2 ∣ 2 * n + 1'),
      ('false: shifted by one', 'theorem t(a, b ∈ ℕ, h: a ∣ b): a ∣ b + 1'),
      (
        'false substitution',
        'theorem t(a, b, k ∈ ℕ, h: b = a * k): b * b = a * k',
      ),
      ('false by remainders', 'theorem t(n ∈ ℕ): 4 ∣ n * (n + 1)'),
      (
        'a lemma whose premise is missing (b may be 0)',
        'theorem t(a, b ∈ ℕ, h: a ∣ b): a ≤ b',
      ),
    ]) {
      test(name, () => expect(provesEach(source), {'t': false}));
    }
  });

  group('inductive types', () {
    const tree = '''
inductive Tree(α: Type):
    leaf
    node(left: Tree(α), value ∈ α, right: Tree(α))

definition size(t: Tree(α)) → ℕ:
    match t:
        leaf ↦ 0
        node(l, v, r) ↦ size(l) + 1 + size(r)

definition mirror(t: Tree(α)) → Tree(α):
    match t:
        leaf ↦ leaf
        node(l, v, r) ↦ node(mirror(r), v, mirror(l))
''';

    test('structural recursion and induction on a user type', () {
      expect(
        provesEach('''
$tree
theorem size_mirror(t: Tree(ℕ)): size(mirror(t)) = size(t)
theorem mirror_mirror(t: Tree(ℕ)): mirror(mirror(t)) = t
theorem size_one(v ∈ ℕ): size(node(leaf, v, leaf)) = 1
'''),
        {'size_mirror': true, 'mirror_mirror': true, 'size_one': true},
      );
    });

    test('a false statement about a user type is not proved', () {
      expect(
        provesEach('''
$tree
theorem mirror_id(t: Tree(ℕ)): mirror(t) = t
'''),
        {'mirror_id': false},
      );
    });

    test('a proposition with several constructors, split by induction', () {
      // `Either` eliminates into `Prop` only (its recursor has no universe
      // of its own); each case uses the constructor's proof field `h`.
      expect(
        provesEach('''
inductive Either(p, q ∈ Prop) → Prop:
    left(h: p)
    right(h: q)

theorem both(p ∈ Prop, e: Either(p, p)): p
'''),
        {'both': true},
      );
    });

    test('mutual, indexed and nested types compile and check', () {
      // Each block goes to the kernel as Lean declares it: the mutual pair
      // together, the family with its index, the nested type through
      // `List` (the kernel's own count of auxiliary types).
      expect(
        provesEach('''
mutual inductive Even:
    ezero
    esucc(o: Odd)

mutual inductive Odd:
    osucc(e: Even)

inductive Vec(α: Type) → ℕ → Type:
    vnil → Vec(α, 0)
    vcons({n ∈ ℕ}, x ∈ α, xs: Vec(α, n)) → Vec(α, n + 1)

inductive Rose:
    node(children: List(Rose))

theorem even_refl(e ∈ Even): e = e
theorem odd_one: osucc(ezero) = osucc(ezero)
theorem vec_refl(v: Vec(ℕ, 1)): v = v
theorem rose_refl(r ∈ Rose): r = r
'''),
        {
          'even_refl': true,
          'odd_one': true,
          'vec_refl': true,
          'rose_refl': true,
        },
      );
    });

    test('induction skips a nested type for the next variable', () {
      // Induction on `r` (nested through `List`) is not built: the search
      // goes on to `n`, which the goal needs.
      expect(
        provesEach('''
inductive Rose:
    node(children: List(Rose))

definition double(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        k + 1 ↦ double(k) + 2

theorem t(r ∈ Rose, n ∈ ℕ): double(n) = 2 * n
'''),
        {'t': true},
      );
    });

    const vectors = '''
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
''';

    test('a match on an indexed family compiles to its recursor (0.48.0)', () {
      // `cons`'s implicit `n` is bound by the minor, not by the arm; the
      // recursive call's index is the field's own. The kernel checks the
      // definitions as they are added.
      final m = NativeModule(vectors);
      expect(
        m.prover.projectDefinitions.map((n) => '$n'),
        containsAll(['M.length', 'M.total', 'M.allBelow']),
      );
      // A closed vector's implicit indices are left to Lean's inference:
      // such a statement is not elaborated natively, with that reason.
      expect(
        () => NativeModule('''
$vectors
theorem two: length(cons(5, cons(7, nil))) = 2
'''),
        throwsA(
          isA<NativeUnsupported>().having(
            (e) => e.reason,
            'reason',
            contains('left to inference'),
          ),
        ),
      );
    });

    test('induction on a vector generalizes its index (0.48.0)', () {
      // `length(v) = n` needs the motive over `n` too; `total_le` the
      // hypothesis on `v` generalized with it and `b` fixed (as Lean's
      // `induction` reverts only what depends on `v`), so the induction
      // hypothesis is an implication the case applies.
      expect(
        provesEach('''
$vectors
theorem length_eq({n ∈ ℕ}, v: Vec(ℕ, n)): length(v) = n
theorem total_le({n ∈ ℕ}, v: Vec(ℕ, n), b ∈ ℕ, h: allBelow(v, b)): total(v) ≤ n * b
theorem wrong({n ∈ ℕ}, v: Vec(ℕ, n)): total(v) ≤ n
'''),
        {'length_eq': true, 'total_le': true, 'wrong': false},
      );
    });

    test('a binder that mentions an index goes into the motive too', () {
      // `w : Vec(ℕ, n)` sits between the index `n` and `v`: induction on
      // `v` reverts it (as Lean's `induction`), else the motive, which
      // abstracts `n`, would be ill-typed. A found proof must check.
      expect(
        provesEach('''
$vectors
theorem length_eq({n ∈ ℕ}, w: Vec(ℕ, n), v: Vec(ℕ, n)): length(v) = n
theorem both({n ∈ ℕ}, w: Vec(ℕ, n), v: Vec(ℕ, n)): length(v) = length(w)
'''),
        {'length_eq': true, 'both': false},
      );
    });

    test('a definition unfolds to a conjunction once, not again', () {
      // `allPos(100000)` computes to `100000 > 0 ∧ allPos(99999)`: its two
      // parts are facts as they are, not split down to 0.
      final stopwatch = Stopwatch()..start();
      expect(
        provesEach('''
definition allPos(n ∈ ℕ) → Prop:
    match n:
        0 ↦ true
        k + 1 ↦ k + 1 > 0 ∧ allPos(k)

theorem first(h: allPos(100000)): 100000 > 0
theorem other(x ∈ ℕ, h: allPos(100000)): x + 0 = x
'''),
        {'first': true, 'other': true},
      );
      expect(stopwatch.elapsed, lessThan(const Duration(seconds: 60)));
    });

    test('a reflexive type: match and induction (0.49.0)', () {
      // `lim(f)`'s recursive call `double(f(n))` is its hypothesis applied
      // (`ih n`); induction's hypothesis there is `∀ n, P(f(n))`, and a
      // hypothesis computing to `False` (`finite(lim(f))`) closes the case.
      expect(
        provesEach('''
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

definition size(o: Ord) → ℕ:
    match o:
        zero ↦ 0
        succ(p) ↦ size(p) + 1
        lim(f) ↦ size(f(0)) + 1

theorem finite_double(o: Ord, h: finite(o)): finite(double(o))
theorem size_double(o: Ord, h: finite(o)): size(double(o)) = 2 * size(o)
theorem two: size(double(succ(zero))) = 2
theorem wrong(o: Ord): size(double(o)) = 2 * size(o)
'''),
        {
          'finite_double': true,
          'size_double': true,
          'two': true,
          'wrong': false,
        },
      );
    });

    test('a vector at a literal index is no induction variable', () {
      // `Vec(ℕ, 1)`: the motive would need `k = 1` carried through the
      // cases; the prover does not build it (the theorem needs `cases`).
      expect(
        provesEach('''
$vectors
theorem one(v: Vec(ℕ, 1)): length(v) = 1
'''),
        {'one': false},
      );
    });

    test('induction on a rule’s derivation (0.48.0)', () {
      // An indexed predicate: the derivation's index is generalized, each
      // rule a case with its own index and an induction hypothesis per
      // premise.
      expect(
        provesEach('''
inductive Le(a ∈ ℕ) → ℕ → Prop:
    refl → Le(a, a)
    step(m ∈ ℕ, h: Le(a, m)) → Le(a, m + 1)

inductive Even → ℕ → Prop:
    zero → Even(0)
    step(n ∈ ℕ, h: Even(n)) → Even(n + 2)

theorem le_of_le(a, b ∈ ℕ, h: Le(a, b)): a ≤ b
theorem even_ne_one(n ∈ ℕ, h: Even(n)): n ≠ 1
theorem even_ne_two(n ∈ ℕ, h: Even(n)): n ≠ 2
'''),
        {'le_of_le': true, 'even_ne_one': true, 'even_ne_two': false},
      );
    });

    test('an arm that reads the matched value is refused (0.48.0)', () {
      // Without a recursive call, every minor runs at the top, where `t` is
      // the value matched: compiled, and the values compute.
      expect(
        provesEach('''
inductive Tree:
    leaf
    node(l: Tree, r: Tree)

definition itself(t: Tree) → Tree:
    match t:
        leaf ↦ t
        node(l, r) ↦ t

theorem node_itself: itself(node(leaf, leaf)) = node(leaf, leaf)
theorem not_leaf: itself(node(leaf, leaf)) = leaf
'''),
        {'node_itself': true, 'not_leaf': false},
      );
      // With one, inside the recursor's minor `t` would be the whole tree
      // at every leaf, not that leaf: a different function than Lean's.
      expect(
        () => NativeModule('''
inductive Tree:
    leaf
    node(l: Tree, r: Tree)

definition depthOf(t: Tree) → Tree:
    match t:
        leaf ↦ t
        node(l, r) ↦ depthOf(l)
'''),
        throwsA(
          isA<NativeUnsupported>().having(
            (e) => e.reason,
            'reason',
            contains('mentions the matched value'),
          ),
        ),
      );
      expect(
        () => NativeModule('''
$vectors
definition self({n ∈ ℕ}, v: Vec(ℕ, n)) → ℕ:
    match v:
        nil ↦ n
        cons(x, xs) ↦ self(xs)
'''),
        throwsA(
          isA<NativeUnsupported>().having(
            (e) => e.reason,
            'reason',
            contains('matched value or its indices'),
          ),
        ),
      );
    });

    test('an equation around a recursive call compiles', () {
      // `alt(k)` is a placeholder while `alt` compiles; typing `= false`
      // must still find its type (`Prop`).
      expect(
        provesEach('''
definition alt(n ∈ ℕ) → Prop:
    match n:
        0 ↦ true
        k + 1 ↦ alt(k) = false

theorem t(n ∈ ℕ): n = n
'''),
        {'t': true},
      );
    });

    test('a non-recursive match on ℕ compiles', () {
      expect(
        provesEach('''
definition pred0(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        k + 1 ↦ k

theorem t: pred0(5) = 4
'''),
        {'t': true},
      );
    });

    test('a match missing a constructor is outside the fragment', () {
      final c = compileOne('''
inductive Color:
    red
    green
    blue

definition isRed(c: Color) → Prop:
    match c:
        red ↦ true
        _ ↦ false
''');
      expectClean(c);
      final m = moduleNamed(c, 'M');
      final elaborator = NativeElaborator();
      final color = m.decls.whereType<IrInductive>().single;
      elaborator.inductive(color, KName.parse('M.Color'));
      expect(
        () => elaborator.definition(
          m.decls.whereType<IrDefinition>().single,
          KName.parse('M.isRed'),
        ),
        throwsA(isA<NativeUnsupported>()),
      );
    });
  });

  test('a false statement is not proved', () {
    expect(provesNatively('theorem t: 2 + 2 = 5'), isFalse);
    expect(
      provesNatively('theorem t(n ∈ ℕ): n + 1 = n', induction: true),
      isFalse,
    );
  });

  test('outside the fragment: left to Lean', () {
    expect(
      () => statementOf('theorem t(x ∈ ℝ): x = x'),
      throwsA(isA<NativeUnsupported>()),
    );
  });

  test('a native certificate round-trips through the writer', () {
    // The snapshot, written back and re-read, is accepted again.
    final lines = writeCertificate(snapshot.env.decls.toList(), snapshot.roots);
    final again = checkCertificate(lines);
    expect(again.env.length, snapshot.env.length);
  });
}
