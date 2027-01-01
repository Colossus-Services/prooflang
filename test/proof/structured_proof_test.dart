// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import '../semantics/support.dart';

/// Structured proofs: `have` claims in ProofLang, each justified, then the
/// goal.
void main() {
  String lean(String source) {
    final c = compileOne(source);
    expectClean(c);
    final env = c.environment;
    return LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
  }

  const sq =
      'theorem t(a ∈ ℝ, b ∈ ℝ): (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2)\n'
      '\n'
      'proof t:\n'
      '    have expand: (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2\n'
      '    have nonneg: (a - b) ^ 2 ≥ 0\n'
      '        by: positivity\n'
      '    strategy automatic\n';

  test('round-trip through the canonical printer', () {
    for (final src in [
      sq,
      // No closing step: the goal is closed by `strategy automatic`.
      'theorem t(n ∈ ℕ): n + 0 = n\n\nproof t:\n    have h: n = n\n',
      // A block `by:` under a claim.
      'theorem t(n ∈ ℕ): n = n\n\n'
          'proof t:\n'
          '    have h: n + 0 = n\n'
          '        by:\n'
          '            simp\n'
          '    by: rfl\n',
    ]) {
      final r = parseString(src);
      expect(r.diagnostics, isEmpty, reason: src);
      final printed = const AstPrinter().printModule(r.module);
      expect(printed, src);
      expect(parseString(printed).module, r.module);
    }
  });

  test('`have` stays an ordinary name outside proofs', () {
    expectClean(compileOne('definition have(n ∈ ℕ) → ℕ: n\n'));
  });

  test('claims are elaborated: an ill-typed claim is an error', () {
    final c = compileOne(
      'theorem t(n ∈ ℕ): n = n\n'
      'proof t:\n'
      '    have bad: n = {1}\n',
    );
    expect(c.hasErrors, isTrue);
  });

  test('a claim may only use names in scope', () {
    final c = compileOne(
      'theorem t(n ∈ ℕ): n = n\n'
      'proof t:\n'
      '    have bad: m = n\n',
    );
    expect(errorCodes(c), contains(SemanticCodes.unknownName.id));
  });

  test('the closing step must come last', () {
    final r = parseString(
      'theorem t(n ∈ ℕ): n = n\n'
      'proof t:\n'
      '    have a: n = n\n'
      '    strategy automatic\n'
      '    have b: n = n\n',
    );
    expect(
      r.diagnostics.map((d) => d.code),
      contains(ParseCodes.expectedProofStep),
    );
  });

  test('a law cannot be proved by a structured proof', () {
    // Law proofs take a single step; `have` there is a parse error.
    final r = parseString(
      'instance I: S:\n'
      '    laws:\n'
      '        l: have h: 1 = 1\n',
    );
    expect(r.diagnostics, isNotEmpty);
  });

  test('IR: each claim is under the context and the earlier claims', () {
    final c = compileOne(sq);
    expectClean(c);
    final t = declNamed(c, 'M', 't') as IrTheorem;
    final p = t.proof as IrStructuredProof;
    expect(p.haves.map((h) => h.name), ['expand', 'nonneg']);
    expect(p.haves.first.proof, isA<IrStrategyProof>());
    expect(p.haves.last.proof, isA<IrTacticProof>());
    expect(p.conclusion, isA<IrStrategyProof>());
    // Distinct claims have distinct obligation ids.
    expect(p.haves.first.id, isNot(p.haves.last.id));
  });

  test('the generated Lean has one `have … := by` per claim', () {
    final out = lean(sq);
    expect(
      out,
      contains(
        '  have expand : ((a + b) ^ 2) = '
        '(((a ^ 2) + (((2 : ℝ) * a) * b)) + (b ^ 2)) := by\n'
        '    first\n',
      ),
    );
    expect(
      out,
      contains(
        '  have nonneg : ((a - b) ^ 2) ≥ (0 : ℝ) := by\n    positivity\n',
      ),
    );
  });

  test('a claim stated by an earlier theorem is resolved directly', () {
    final out = lean(
      'theorem add_zero(n ∈ ℕ): n + 0 = n\n'
      'proof add_zero: strategy automatic\n'
      'theorem t(n ∈ ℕ): n + 0 + 0 = n\n'
      'proof t:\n'
      '    have once: n + 0 = n\n'
      '    strategy automatic\n',
    );
    // Same sequent (n : ℕ ⊢ n + 0 = n) as `add_zero`.
    expect(
      out,
      contains('  have once : (n + 0) = n := by\n    exact M.add_zero n\n'),
    );
  });

  group('the portfolio sees |·| and divisions (0.27.0)', () {
    test('linarith with the facts |·| hides, a bound on |t| split', () {
      final out = lean(
        'theorem t(x, a, e ∈ ℝ, h: |x - a| < e): x < a + e\n'
        'proof t: strategy automatic\n',
      );
      expect(
        out,
        contains(
          '(first | refine abs_lt.mpr ⟨?_, ?_⟩ | refine abs_le.mpr ⟨?_, ?_⟩ '
          '| skip) <;> linarith [abs_nonneg (x - a), le_abs_self (x - a), '
          'neg_abs_le (x - a)]',
        ),
      );
    });

    test('the goal’s |·| first, then the latest hypotheses’ (0.35.0)', () {
      // Twelve earlier `|cᵢ|` would fill the list in the context's order and
      // leave the goal's `|p + q|` out; and `|p + q|`, `|p · q|` bring the
      // triangle inequality and `abs_mul`.
      final hypotheses = [for (var i = 0; i < 12; i++) 'h$i: |c$i| > 0']
          .join(', ');
      final variables = [for (var i = 0; i < 12; i++) 'c$i'].join(', ');
      final out = lean(
        'theorem t($variables, p, q, e ∈ ℝ, $hypotheses, '
        'hm: |p * q| < e): |p + q| < e\n'
        'proof t: strategy automatic\n',
      );
      expect(
        out,
        contains(
          'linarith [abs_nonneg (p + q), le_abs_self (p + q), '
          'neg_abs_le (p + q), abs_add_le (p) (q), abs_nonneg (p * q), '
          'le_abs_self (p * q), neg_abs_le (p * q), abs_mul (p) (q), '
          'abs_nonneg (c11),',
        ),
      );
      // Twelve in all: `|c0|` and `|c1|`, the earliest, are past the limit.
      expect(out, isNot(contains('abs_nonneg (c1)')));
      expect(out, contains('abs_nonneg (c2)'));
    });

    test('the supremum’s facts, each tried, then linarith (0.38.0)', () {
      final out = lean(
        'extern Sup(S: Set(ℝ)) → ℝ = sSup from '
        'Mathlib.Algebra.Order.Archimedean.Real.Basic\n'
        'definition UpperBound(S: Set(ℝ), b ∈ ℝ) → Prop: ∀ x ∈ S: x ≤ b\n'
        'theorem t(S: Set(ℝ), x, b ∈ ℝ, hne: ∃ y ∈ ℝ: y ∈ S, '
        'hb: UpperBound(S, b), hx: x ∈ S, h3: Sup(S) < 3): x - 1 < Sup(S)\n'
        'proof t: strategy automatic\n',
      );
      // `le_csSup` from each other hypothesis about `S` and `hx`;
      // `csSup_le` from each two (`hne` under its `∃`, too).
      expect(out, contains('(try have := le_csSup hne hx)'));
      expect(out, contains('(try have := le_csSup hb hx)'));
      expect(out, contains('(try have := csSup_le hne hb)'));
      expect(
        out,
        contains(
          '(try have := csSup_le hb hne); (first | refine abs_lt.mpr '
          '⟨?_, ?_⟩ | refine abs_le.mpr ⟨?_, ?_⟩ | skip) <;> linarith',
        ),
      );
      // `h3` mentions `S` only inside `Sup(S)`: it bounds nothing.
      expect(out, isNot(contains('le_csSup h3')));
      expect(out, isNot(contains('csSup_le h3')));
      // Late in the portfolio, after `field_simp`.
      expect(
        out.indexOf('le_csSup'),
        greaterThan(out.indexOf('(intros; field_simp; done)')),
      );
      // No `Sup`, no such alternative.
      final plain = lean(
        'theorem t(x ∈ ℝ, h: x > 0): x ≥ 0\nproof t: strategy automatic\n',
      );
      expect(plain, isNot(contains('le_csSup')));
    });

    test('the infimum’s facts and √t’s (0.41.0)', () {
      final out = lean(
        'extern Inf(S: Set(ℝ)) → ℝ = sInf from '
        'Mathlib.Algebra.Order.Archimedean.Real.Basic\n'
        'definition LowerBound(S: Set(ℝ), b ∈ ℝ) → Prop: ∀ x ∈ S: b ≤ x\n'
        'definition BoundedBelow(S: Set(ℝ)) → Prop: '
        '∃ b ∈ ℝ: LowerBound(S, b)\n'
        'theorem t(S: Set(ℝ), x, b ∈ ℝ, hne: ∃ y ∈ ℝ: y ∈ S, '
        'hb: LowerBound(S, b), hS: BoundedBelow(S), hx: x ∈ S): '
        'Inf(S) - 1 < x + sqrt(2)\n'
        'proof t: strategy automatic\n',
      );
      expect(out, contains('(try have := csInf_le hS hx)'));
      expect(out, contains('(try have := le_csInf hne hb)'));
      // The `√` facts in the same alternative, before the one `linarith`
      // (`Inf(S) ≤ x` and `0 ≤ √2` together, as the native `linarith` has
      // them); a numeral's sign by `norm_num`.
      expect(
        out,
        contains(
          '(try have := Real.sqrt_nonneg ((2 : ℝ))); (try have := '
          'Real.mul_self_sqrt (show (0 : ℝ) ≤ (2 : ℝ) by norm_num)); '
          '(first | refine abs_lt.mpr',
        ),
      );
      final alternative = out
          .split('\n')
          .firstWhere((l) => l.contains('Real.sqrt_nonneg'));
      expect(alternative, contains('csInf_le hS hx'));
    });

    test('a goal with a quotient: cleared or multiplied out, then linarith '
        '(0.42.0)', () {
      final out = lean(
        'theorem t(x, e, d ∈ ℝ, hd: d > 0, h: x < e * d): x / d < e\n'
        'proof t: strategy automatic\n',
      );
      expect(out, contains('| (intros; field_simp; linarith; done)'));
      expect(
        out,
        contains(
          '| (intros; (try simp only [gt_iff_lt, ge_iff_le]); '
          'rw [div_lt_iff₀ (by linarith)]; linarith; done)',
        ),
      );
      // After `field_simp` alone (and the facts' alternative): late.
      expect(
        out.indexOf('field_simp; linarith'),
        greaterThan(out.indexOf('(intros; field_simp; done)')),
      );
      // `xⁿ ≥ 0` for a symbolic power, in the facts' alternative.
      final power = lean(
        'theorem t(x, r ∈ ℝ, n ∈ ℕ, h0: 0 ≤ r): x ≤ x + r ^ n\n'
        'proof t: strategy automatic\n',
      );
      expect(
        power,
        contains(
          '(try have := pow_nonneg (show (0 : ℝ) ≤ r by first | positivity '
          '| linarith) (n))',
        ),
      );
      // No quotient in the goal: none of these.
      final plain = lean(
        'theorem t(x, e ∈ ℝ, h: x < e): x ≤ e\nproof t: strategy automatic\n',
      );
      expect(plain, isNot(contains('div_lt_iff₀')));
      expect(plain, isNot(contains('field_simp; linarith')));
    });

    test('a negative denominator, and a hypothesis with a quotient '
        '(0.43.0)', () {
      final out = lean(
        'theorem t(x, e, d ∈ ℝ, hd: d < 0, h: x > e * d): x / d < e\n'
        'proof t: strategy automatic\n',
      );
      expect(out, contains('rw [div_lt_iff_of_neg (by linarith)]; linarith'));
      final hyp = lean(
        'theorem t(x, e, d ∈ ℝ, hd: d > 0, h: x / d < e): x < e * d\n'
        'proof t: strategy automatic\n',
      );
      // The hypothesis multiplied out, the goal having no quotient.
      expect(
        hyp,
        contains(
          '(try simp only [gt_iff_lt, ge_iff_le] at h); (first | '
          'rw [div_lt_iff₀ (by linarith)] at h | ',
        ),
      );
      expect(hyp, isNot(contains('rw [div_lt_iff₀ (by linarith)]; linarith')));
      // Before `field_simp`, whose heartbeat timeout `first` does not catch.
      expect(
        hyp.indexOf('at h); (first |'),
        lessThan(hyp.indexOf('(intros; field_simp; done)')),
      );
      // Nested quotients: one rewrite and up to two more, a sign by
      // `nlinarith`; never `repeat`.
      expect(
        out,
        contains('rw [le_div_iff_of_neg (by nlinarith)]); (try (first | '),
      );
      expect(out, isNot(contains('repeat (first')));
      // `xⁿ ≥ 0` before the `linarith` that ends a quotient alternative.
      final power = lean(
        'theorem t(x, r, d ∈ ℝ, n ∈ ℕ, hd: d > 0, hr: 0 ≤ r, '
        'h: x + r ^ n < d): x / d < 1\n'
        'proof t: strategy automatic\n',
      );
      expect(
        power,
        matches(RegExp(r'\(try \(first \| [^\n]*\(try have := pow_nonneg')),
      );
    });

    test('a goal with a sum gets its last term split off (0.46.0)', () {
      final out = lean(
        'theorem t(f: ℕ → ℝ, m ∈ ℕ): (∑ k ∈ range(m + 1): f(k)) = '
        '(∑ k ∈ range(m): f(k)) + f(m)\n'
        'proof t: strategy automatic\n',
      );
      expect(
        out,
        contains(
          '| (intros; simp only [Finset.sum_range_succ, '
          'Finset.sum_range_zero] at *; (first | done | ring1 | linarith); '
          'done)',
        ),
      );
      // Before `field_simp`; and none for a goal without a sum.
      expect(
        out.indexOf('Finset.sum_range_succ, Finset'),
        lessThan(out.indexOf('(intros; field_simp; done)')),
      );
      final plain = lean(
        'theorem t(x ∈ ℝ, h: x > 0): x ≥ 0\n'
        'proof t: strategy automatic\n',
      );
      expect(plain, isNot(contains('Finset.sum_range_succ')));
      // A sum at ℕ keeps its portfolio: the native prover splits only ℝ's.
      final naturals = lean(
        'theorem t(f: ℕ → ℕ, m ∈ ℕ): (∑ k ∈ range(m + 1): f(k)) = '
        '(∑ k ∈ range(m): f(k)) + f(m)\n'
        'proof t: strategy automatic\n',
      );
      expect(naturals, isNot(contains('Finset.sum_range_succ')));
    });

    test('field_simp is the last alternative, and its module imported', () {
      final out = lean(
        'theorem t(e ∈ ℝ): e = e\n'
        'proof t: strategy automatic\n',
      );
      // After aesop: a heartbeat timeout escapes `first`.
      expect(
        out,
        contains(
          '    | (intros; aesop; done)\n'
          '    | (intros; field_simp; done)\n',
        ),
      );
    });

    test('field_simp comes after the applied hypotheses too', () {
      final out = lean(
        'theorem t(p, q: Prop, hpq: p → q, hp: p): q\n'
        'proof t: strategy automatic\n',
      );
      expect(
        out,
        contains(
          'linarith | omega | positivity | norm_num; done)\n'
          '    | (intros; field_simp; done)\n',
        ),
      );
      expect(out, contains('import Mathlib.Tactic.FieldSimp'));
    });

    test('a bound written with > splits too (refine, not rw)', () {
      final out = lean(
        'theorem t(x, e ∈ ℝ, h: |x| < e / 2, he: e > 0): e > |x|\n'
        'proof t: strategy automatic\n',
      );
      expect(out, contains('refine abs_lt.mpr ⟨?_, ?_⟩'));
      expect(out, isNot(contains('rw [abs_lt]')));
    });

    test('a |t| under a binder of its own is left out', () {
      final out = lean(
        'theorem t(a, e ∈ ℝ, h: ∀ x ∈ ℝ: |x - a| < e): e > 0 ∨ e ≤ 0\n'
        'proof t: strategy automatic\n',
      );
      expect(out, isNot(contains('abs_nonneg')));
    });
  });

  group('structural induction on a user type (0.34.0)', () {
    const types =
        'inductive Tree:\n'
        '    leaf\n'
        '    node(l: Tree, r: Tree)\n'
        '\n'
        'definition size(t: Tree) → ℕ:\n'
        '    match t:\n'
        '        leaf ↦ 0\n'
        '        node(l, r) ↦ size(l) + size(r) + 1\n'
        '\n';
    const source =
        '${types}theorem nonneg(t: Tree): size(t) ≥ 0\n'
        '\n'
        'proof nonneg:\n'
        '    induction t\n'
        '        leaf:\n'
        '            strategy automatic\n'
        '        node(l, r), ihl, ihr:\n'
        '            have step: size(node(l, r)) = size(l) + size(r) + 1\n'
        '            strategy automatic\n';

    IrStructuralInductionProof inductionOf(Compilation c) =>
        moduleNamed(c, 'M').decls.whereType<IrTheorem>().single.proof!
            as IrStructuralInductionProof;

    test('round-trip through the canonical printer', () {
      final r = parseString(source);
      expect(r.diagnostics, isEmpty);
      final printed = const AstPrinter().printModule(r.module);
      expect(printed, source);
      expect(parseString(printed).module, r.module);
    });

    test(
      'the IR: a case per constructor, a hypothesis per recursive field',
      () {
        final c = compileOne(source);
        expectClean(c);
        final s = inductionOf(c);
        expect(s.inductive.name, 'Tree');
        expect(
          [for (final c in s.cases) c.constructor.name],
          ['Tree.leaf', 'Tree.node'],
        );
        expect(s.cases.last.fieldNames, ['l', 'r']);
        expect(s.cases.last.hypothesisNames, ['ihl', 'ihr']);
        expect(s.cases.first.hypothesisTypes, isEmpty);
      },
    );

    test('the generated Lean: induction … with, its constructors', () {
      final out = lean(source);
      expect(out, contains('  induction t with\n  | leaf =>\n'));
      expect(out, contains('  | node l r ihl ihr =>\n      have step : '));
    });

    test('the cases must follow the constructors, with their fields', () {
      for (final (cases, message) in [
        (
          '        node(l, r), ihl, ihr:\n'
              '            strategy automatic\n'
              '        leaf:\n'
              '            strategy automatic\n',
          "case 'node' where 'leaf' comes",
        ),
        (
          '        leaf:\n'
              '            strategy automatic\n'
              '        node(l), ihl:\n'
              '            strategy automatic\n',
          "'node' has 2 field(s), named 1 here",
        ),
        (
          '        leaf:\n'
              '            strategy automatic\n'
              '        node(l, r), ih:\n'
              '            strategy automatic\n',
          "'node' has 2 recursive field(s)",
        ),
      ]) {
        final c = compileOne(
          '${types}theorem nonneg(t: Tree): size(t) ≥ 0\n'
          '\n'
          'proof nonneg:\n'
          '    induction t\n'
          '$cases',
        );
        expect(
          c.diagnostics.map((d) => d.message).join('\n'),
          contains(message),
        );
      }
    });

    test('the variable is not nameable in the cases', () {
      final c = compileOne(
        '${types}theorem nonneg(t: Tree): size(t) ≥ 0\n'
        '\n'
        'proof nonneg:\n'
        '    induction t\n'
        '        leaf:\n'
        '            have e: size(t) = 0\n'
        '            strategy automatic\n'
        '        node(l, r), ihl, ihr:\n'
        '            strategy automatic\n',
      );
      expect(errorCodes(c), contains(SemanticCodes.unknownName.id));
    });

    group('a type of its own with `zero` and `succ`', () {
      const peano =
          'inductive MyNat:\n'
          '    zero\n'
          '    succ(n: MyNat)\n'
          '\n'
          'definition twice(m: MyNat) → ℕ:\n'
          '    match m:\n'
          '        zero ↦ 0\n'
          '        succ(n) ↦ twice(n) + 2\n'
          '\n'
          'theorem even(m: MyNat): twice(m) ≥ 0\n'
          '\n'
          'proof even:\n'
          '    induction m\n'
          '        zero:\n'
          '            strategy automatic\n';

      test('`succ(k), ih:`: its constructors, and the printer agrees', () {
        final source =
            '$peano'
            '        succ(k), ih:\n'
            '            strategy automatic\n';
        final r = parseString(source);
        expect(r.diagnostics, isEmpty);
        final printed = const AstPrinter().printModule(r.module);
        expect(printed, source);
        expect(parseString(printed).module, r.module);
        final c = compileOne(source);
        expectClean(c);
        final s = inductionOf(c);
        expect(s.inductive.name, 'MyNat');
        expect(s.cases.last.hypothesisNames, ['ih']);
      });

      test('`succ k, ih:` (ℕ\'s form) is its constructors\' cases too', () {
        final c = compileOne(
          '$peano'
          '        succ k, ih:\n'
          '            strategy automatic\n',
        );
        expectClean(c);
        final s = inductionOf(c);
        expect(
          [for (final c in s.cases) c.constructor.name],
          ['MyNat.zero', 'MyNat.succ'],
        );
        expect(s.cases.last.fieldNames, ['k']);
      });
    });

    test('a recursive field other than the type itself is refused', () {
      final c = compileOne(
        'inductive Wide:\n'
        '    leaf\n'
        '    node(f: ℕ → Wide)\n'
        '\n'
        'theorem t(w: Wide): w = w\n'
        '\n'
        'proof t:\n'
        '    induction w\n'
        '        leaf:\n'
        '            strategy automatic\n'
        '        node(f):\n'
        '            strategy automatic\n',
      );
      expect(
        c.diagnostics.map((d) => d.message).join('\n'),
        contains("the field 'f' of 'node' holds Wide other than directly"),
      );
    });

    test('`induction t` again inside its own case is refused', () {
      final c = compileOne(
        '${types}theorem nonneg(t: Tree): size(t) ≥ 0\n'
        '\n'
        'proof nonneg:\n'
        '    induction t\n'
        '        leaf:\n'
        '            induction t\n'
        '                leaf:\n'
        '                    strategy automatic\n'
        '                node(a, b), iha, ihb:\n'
        '                    strategy automatic\n'
        '        node(l, r), ihl, ihr:\n'
        '            strategy automatic\n',
      );
      expect(
        c.diagnostics.map((d) => d.message).join('\n'),
        contains("'induction' on 't', which the enclosing"),
      );
    });
  });

  group('cases on a number\'s shape (0.33.0)', () {
    const source =
        'theorem t(n ∈ ℕ, h: n ≥ 1): n * n ≥ 1\n'
        '\n'
        'proof t:\n'
        '    cases n:\n'
        '        0:\n'
        '            strategy automatic\n'
        '        1:\n'
        '            strategy automatic\n'
        '        k + 2:\n'
        '            have big: (k + 2) * (k + 2) ≥ 4\n'
        '            strategy automatic\n';

    IrShapeCasesProof casesOf(Compilation c) =>
        moduleNamed(c, 'M').decls.whereType<IrTheorem>().single.proof!
            as IrShapeCasesProof;

    test('round-trip through the canonical printer', () {
      final r = parseString(source);
      expect(r.diagnostics, isEmpty);
      final printed = const AstPrinter().printModule(r.module);
      expect(printed, source);
      expect(parseString(printed).module, r.module);
    });

    test('the IR: a case per shape, `h` again in each', () {
      final c = compileOne(source);
      expectClean(c);
      final s = casesOf(c);
      expect(s.cases, hasLength(3));
      expect(s.offset, 2);
      expect(s.generalized, [1]);
      // `h: 0 ≥ 1` in the first case: the hypothesis at the shape.
      for (final shape in s.cases) {
        expect(shape.hypotheses, hasLength(1));
      }
      expect(s.cases.last.proof.steps.single, isA<IrHave>());
    });

    test('the generated Lean: revert, match, intro', () {
      final out = lean(source);
      expect(
        out,
        contains('  revert h\n  match n with\n  | 0 =>\n      intro h\''),
      );
      expect(out, contains('  | k + 2 =>\n      intro h\'\n      have big : '));
    });

    test('`n` is not nameable in the cases; `h` is, at the shape', () {
      String proof(String step) =>
          'theorem t(n ∈ ℕ, h: n ≥ 1): n ≥ 0\n'
          '\n'
          'proof t:\n'
          '    cases n:\n'
          '        0:\n'
          '            $step\n'
          '            strategy automatic\n'
          '        k + 1:\n'
          '            strategy automatic\n';
      expect(
        errorCodes(compileOne(proof('have e: n = 0'))),
        contains(SemanticCodes.unknownName.id),
      );
      // The case's own `h: 0 ≥ 1` (the original, `n ≥ 1`, is replaced).
      expectClean(compileOne(proof('have e: 0 ≥ 1')));
      final c = compileOne(proof('have e: 0 ≥ 1'));
      final first =
          (moduleNamed(c, 'M').decls.whereType<IrTheorem>().single.proof!
                  as IrShapeCasesProof)
              .cases
              .first;
      expect(first.hypotheses.single, isA<IrBinary>());
    });

    test('the cases come in order, the last one `k + c`', () {
      for (final arms in [
        '        1:\n            strategy automatic\n'
            '        k + 2:\n            strategy automatic\n',
        '        0:\n            strategy automatic\n'
            '        k + 2:\n            strategy automatic\n',
        '        0:\n            strategy automatic\n',
      ]) {
        final r = parseString(
          'theorem t(n ∈ ℕ): n ≥ 0\n\nproof t:\n    cases n:\n$arms',
        );
        expect(r.diagnostics, isNotEmpty, reason: arms);
      }
    });

    test('a cast of the variable is refused (use induction)', () {
      final c = compileOne(
        'theorem t(x ∈ ℝ, n ∈ ℕ): n * x = n * x\n'
        '\n'
        'proof t:\n'
        '    cases n:\n'
        '        0:\n'
        '            strategy automatic\n'
        '        k + 1:\n'
        '            strategy automatic\n',
      );
      expect(errorCodes(c), contains(TypeCodes.typeMismatch.id));
    });

    test('`decide` in the portfolio, for a goal without variables only', () {
      final out = lean(
        'definition f(n ∈ ℕ) → ℕ: n + 1\n'
        'theorem t: f(2) = 3\n'
        'proof t: strategy automatic\n'
        'theorem u(n ∈ ℕ): f(n) = n + 1\n'
        'proof u: strategy automatic\n',
      );
      expect('(intros; decide; done)'.allMatches(out).length, 1);
      // Last of its portfolio: after `field_simp` (and anything else the
      // codegen adds), as a heartbeat timeout escapes `first`.
      final portfolio = out.substring(out.indexOf('theorem t'));
      final decide = portfolio.indexOf('(intros; decide; done)');
      expect(decide, greaterThan(portfolio.indexOf('field_simp')));
      final next = portfolio.indexOf('\n', decide);
      expect(
        portfolio.substring(next + 1).trimLeft(),
        isNot(startsWith('| (')),
      );
    });

    test('a nested `cases` reverts only what Lean still has', () {
      // `h: n ≥ m` is reverted by the outer `cases n:`; the inner `cases
      // m:` reverts the case's own `h` (the original is gone in Lean).
      final source =
          'theorem t(m, n ∈ ℕ, h: n ≥ m): n + m ≥ m\n'
          '\n'
          'proof t:\n'
          '    cases n:\n'
          '        0:\n'
          '            cases m:\n'
          '                0:\n'
          '                    strategy automatic\n'
          '                j + 1:\n'
          '                    strategy automatic\n'
          '        k + 1:\n'
          '            strategy automatic\n';
      final c = compileOne(source);
      expectClean(c);
      final outer =
          moduleNamed(c, 'M').decls.whereType<IrTheorem>().single.proof!
              as IrShapeCasesProof;
      final inner = outer.cases.first.proof.conclusion as IrShapeCasesProof;
      // Context: m, n, h, h' (the case's): only h' (3) generalized.
      expect(inner.generalized, [3]);
      final out = lean(source);
      expect(out, isNot(contains('revert h h')));
    });

    test('a nested strong induction does not ask the replaced hypothesis', () {
      final c = compileOne(
        'theorem t(m, n ∈ ℕ, h: n ≥ m): n + m ≥ m\n'
        '\n'
        'proof t:\n'
        '    cases n:\n'
        '        0:\n'
        '            induction m strong, ih:\n'
        '                strategy automatic\n'
        '        k + 1:\n'
        '            strategy automatic\n',
      );
      expectClean(c);
      final outer =
          moduleNamed(c, 'M').decls.whereType<IrTheorem>().single.proof!
              as IrShapeCasesProof;
      final inner =
          outer.cases.first.proof.conclusion as IrStrongInductionProof;
      expect(inner.generalized, [3]);
    });

    test('`cases n:` on the variable its enclosing `cases` replaced', () {
      final c = compileOne(
        'theorem t(n ∈ ℕ, h: n ≥ 1): n ≥ 0\n'
        '\n'
        'proof t:\n'
        '    cases n:\n'
        '        0:\n'
        '            cases n:\n'
        '                0:\n'
        '                    strategy automatic\n'
        '                j + 1:\n'
        '                    strategy automatic\n'
        '        k + 1:\n'
        '            have e: k + 1 ≥ 0\n'
        '            strategy automatic\n',
      );
      final messages = c.diagnostics.map((d) => d.message).join('\n');
      expect(messages, contains("'cases' on 'n', which the enclosing"));
      // The enclosing step still hides `n` afterwards: only one error.
      expect(errorCodes(c), [SemanticCodes.unknownName.id]);
    });

    test('its errors name `cases`, not `induction`', () {
      final c = compileOne(
        'theorem t(n ∈ ℕ, h: n ≥ 1): n ≥ 0\n'
        '\n'
        'proof t:\n'
        '    cases h:\n'
        '        0:\n'
        '            strategy automatic\n'
        '        k + 1:\n'
        '            strategy automatic\n',
      );
      final messages = c.diagnostics.map((d) => d.message).join('\n');
      expect(messages, contains("'cases' needs a variable of ℕ"));
      expect(messages, isNot(contains("'induction'")));
    });
  });

  group('strong induction (0.32.0)', () {
    const source =
        'theorem t(n ∈ ℕ, h: n ≥ 1): n * n ≥ 1\n'
        '\n'
        'proof t:\n'
        '    induction n strong, ih:\n'
        '        have square: n * n ≥ n\n'
        '        strategy automatic\n';

    IrStrongInductionProof strongOf(Compilation c) =>
        moduleNamed(c, 'M').decls.whereType<IrTheorem>().single.proof!
            as IrStrongInductionProof;

    test('round-trip through the canonical printer', () {
      final r = parseString(source);
      expect(r.diagnostics, isEmpty);
      final printed = const AstPrinter().printModule(r.module);
      expect(printed, source);
      expect(parseString(printed).module, r.module);
    });

    test('the IR: ih over every smaller number, `h` generalized', () {
      final c = compileOne(source);
      expectClean(c);
      final s = strongOf(c);
      expect(s.variable, 0);
      expect(s.hypothesis, 'ih');
      // `h: n ≥ 1` mentions `n`: a premise of `ih` at each `k`.
      expect(s.generalized, [1]);
      final ih = s.hypothesisType as IrQuant;
      expect(ih.kind, IrQuantKind.forall);
      final premises = ih.body as IrBinary;
      expect(premises.op, IrBinaryOp.implies);
      expect((premises.left as IrBinary).op, IrBinaryOp.lt);
      expect((premises.right as IrBinary).op, IrBinaryOp.implies);
    });

    test('the generated Lean: induction … using Nat.strongRecOn', () {
      final out = lean(source);
      expect(
        out,
        contains(
          '  induction n using Nat.strongRecOn with\n'
          '  | ind n ih =>\n'
          '      have square : ',
        ),
      );
    });

    test('`n` stays nameable in the step (Lean names it again)', () {
      expectClean(
        compileOne(
          'theorem t(n ∈ ℕ): n ≥ 0\n'
          '\n'
          'proof t:\n'
          '    induction n strong, ih:\n'
          '        have h: n + 0 = n\n'
          '        strategy automatic\n',
        ),
      );
    });

    test('a variable mentioning `n` is still refused', () {
      // Only hypotheses are generalized.
      final c = compileOne(
        'theorem t(n ∈ ℕ, s: Set(Fin(n + 1))): n ≥ 0\n'
        '\n'
        'proof t:\n'
        '    induction n strong, ih:\n'
        '        strategy automatic\n',
      );
      expect(
        c.diagnostics.map((d) => d.message),
        contains("'induction' on 'n', which 's' mentions"),
      );
    });

    test('excluded middle in the portfolio, for `P ∨ ¬P` only', () {
      final out = lean(
        'definition P(n ∈ ℕ) → Prop: n = 0\n'
        'theorem t(n ∈ ℕ): P(n) ∨ ¬P(n)\n'
        'proof t: strategy automatic\n'
        'theorem u(n ∈ ℕ): n = n\n'
        'proof u: strategy automatic\n',
      );
      expect('exact Classical.em _'.allMatches(out).length, 1);
    });
  });

  group('induction (0.31.0)', () {
    const source =
        'definition sum(n ∈ ℕ) → ℕ:\n'
        '    match n:\n'
        '        0 ↦ 0\n'
        '        k + 1 ↦ sum(k) + (k + 1)\n'
        '\n'
        'theorem gauss(n ∈ ℕ): 2 * sum(n) = n * (n + 1)\n'
        '\n'
        'proof gauss:\n'
        '    induction n\n'
        '        zero:\n'
        '            strategy automatic\n'
        '        succ k, ih:\n'
        '            have step: sum(k + 1) = sum(k) + (k + 1)\n'
        '            strategy automatic\n';

    IrInductionProof inductionOf(Compilation c, String name) =>
        moduleNamed(c, 'M').decls
                .whereType<IrTheorem>()
                .firstWhere((t) => t.ref.name == name)
                .proof!
            as IrInductionProof;

    test('round-trip through the canonical printer', () {
      final r = parseString(source);
      expect(r.diagnostics, isEmpty);
      final printed = const AstPrinter().printModule(r.module);
      expect(printed, source);
      expect(parseString(printed).module, r.module);
    });

    test('the IR: the goal at 0, at k with ih, and at k + 1', () {
      final c = compileOne(source);
      expectClean(c);
      final i = inductionOf(c, 'gauss');
      expect(i.variable, 0);
      expect((i.predecessor, i.hypothesis), ('k', 'ih'));
      expect(i.castsPushed, isFalse);
      // `2 * sum(0) = 0 * (0 + 1)`, under the context `n`.
      expect(i.zeroGoal, isA<IrBinary>());
      expect(i.succ.steps.single, isA<IrHave>());
    });

    test('the generated Lean: induction … with, its two cases', () {
      final out = lean(source);
      expect(out, contains('  induction n with\n  | zero =>\n'));
      expect(out, contains('  | succ k ih =>\n      have step : '));
    });

    test('a cast of the variable is pushed to the leaves', () {
      // `↑n` at ℝ: the `succ` case states `↑k + 1`, and Lean's goal is
      // rewritten by `Nat.cast_succ` first (those casts only).
      const bernoulli =
          'theorem t(x ∈ ℝ, hx: -1 ≤ x, n ∈ ℕ): 1 + n * x ≤ (1 + x)^n\n'
          '\n'
          'proof t:\n'
          '    induction n\n'
          '        zero:\n'
          '            strategy automatic\n'
          '        succ k, ih:\n'
          '            strategy automatic\n';
      final c = compileOne(bernoulli);
      expectClean(c);
      expect(inductionOf(c, 't').castsPushed, isTrue);
      expect(
        lean(bernoulli),
        contains('  | succ k ih =>\n      simp only [Nat.cast_succ]\n'),
      );
    });

    test('a predecessor named as the variable is renamed in Lean', () {
      final out = lean(
        'theorem t(k ∈ ℕ): k + 0 = k\n'
        '\n'
        'proof t:\n'
        '    induction k\n'
        '        zero:\n'
        '            strategy automatic\n'
        '        succ k, ih:\n'
        '            strategy automatic\n',
      );
      expect(out, contains("  | succ k' ih =>\n"));
    });

    test('the variable must be a natural number in context', () {
      final notNat = compileOne(
        'theorem t(x ∈ ℝ): x = x\n'
        '\n'
        'proof t:\n'
        '    induction x\n'
        '        zero:\n'
        '            strategy automatic\n'
        '        succ k, ih:\n'
        '            strategy automatic\n',
      );
      expect(errorCodes(notNat), contains(TypeCodes.typeMismatch.id));
      final unknown = compileOne(
        'theorem t(n ∈ ℕ): n = n\n'
        '\n'
        'proof t:\n'
        '    induction m\n'
        '        zero:\n'
        '            strategy automatic\n'
        '        succ k, ih:\n'
        '            strategy automatic\n',
      );
      expect(errorCodes(unknown), contains(SemanticCodes.unknownName.id));
    });

    test('the variable is not nameable inside its cases', () {
      // Lean's `induction n with` removes `n` from both cases: a step
      // naming it would be accepted here and fail there.
      for (final step in ['have h: n ≥ 0', 'use n']) {
        for (final block in ['zero', 'succ']) {
          final zero = block == 'zero' ? '            $step\n' : '';
          final succ = block == 'succ' ? '            $step\n' : '';
          final c = compileOne(
            'theorem t(n ∈ ℕ): ∃ m ∈ ℕ: m ≥ 0\n'
            '\n'
            'proof t:\n'
            '    induction n\n'
            '        zero:\n'
            '$zero'
            '            strategy automatic\n'
            '        succ k, ih:\n'
            '$succ'
            '            strategy automatic\n',
          );
          expect(
            errorCodes(c),
            contains(SemanticCodes.unknownName.id),
            reason: '$step in $block',
          );
        }
      }
    });

    test('no hypothesis may mention the variable', () {
      // Lean would revert `h` into the goal, changing both cases.
      final c = compileOne(
        'theorem t(n ∈ ℕ, h: n > 0): n ≥ 1\n'
        '\n'
        'proof t:\n'
        '    induction n\n'
        '        zero:\n'
        '            strategy automatic\n'
        '        succ k, ih:\n'
        '            strategy automatic\n',
      );
      expect(errorCodes(c), contains(TypeCodes.typeMismatch.id));
    });

    test('the cases must be `zero:` then `succ k, ih:`', () {
      final r = parseString(
        'theorem t(n ∈ ℕ): n = n\n'
        '\n'
        'proof t:\n'
        '    induction n\n'
        '        succ k, ih:\n'
        '            strategy automatic\n'
        '        zero:\n'
        '            strategy automatic\n',
      );
      expect(r.diagnostics, isNotEmpty);
    });

    test('`induction` stays an ordinary name, and a strategy', () {
      expectClean(compileOne('definition induction(n ∈ ℕ) → ℕ: n\n'));
      expectClean(
        compileOne(
          'theorem t(n ∈ ℕ): n + 0 = n\n'
          'proof t: strategy induction(on = n)\n',
        ),
      );
    });
  });

  group('suppose, cases and split (0.26.0)', () {
    const source =
        'theorem unique(a, b ∈ ℝ, h: a ≤ b, k: b ≤ a): a = b\n'
        '\n'
        'proof unique:\n'
        '    suppose hab\n'
        '    strategy automatic\n'
        '\n'
        'theorem square(x ∈ ℝ): x * x ≥ 0\n'
        '\n'
        'proof square:\n'
        '    cases h: x ≥ 0 ∨ x < 0\n'
        '        left:\n'
        '            strategy automatic\n'
        '        right:\n'
        '            have neg: -x > 0\n'
        '            strategy automatic\n'
        '\n'
        'theorem both(x ∈ ℝ, h: x > 1): x > 0 ∧ x > -1\n'
        '\n'
        'proof both:\n'
        '    split\n'
        '        left:\n'
        '            strategy automatic\n'
        '        right:\n'
        '            strategy automatic\n';

    test('round-trip through the canonical printer', () {
      final r = parseString(source);
      expect(r.diagnostics, isEmpty);
      final printed = const AstPrinter().printModule(r.module);
      expect(printed, source);
      expect(parseString(printed).module, r.module);
    });

    test('the IR: a suppose step, a cases and a split proof', () {
      final c = compileOne(source);
      expectClean(c);
      IrProofSpec? proofOf(String name) => moduleNamed(c, 'M').decls
          .whereType<IrTheorem>()
          .firstWhere((t) => t.ref.name == name)
          .proof;
      final unique = proofOf('unique')! as IrStructuredProof;
      expect(unique.steps.single, isA<IrSuppose>());
      // After `suppose`, the goal is `False`.
      expect(unique.goal, const IrBoolProp(false));
      // A proof that is only `cases` (or `split`) is that step itself.
      final cases = proofOf('square')! as IrCasesProof;
      expect(cases.disjunction.op, IrBinaryOp.or);
      expect(cases.right.steps.single, isA<IrHave>());
      final both = proofOf('both');
      expect(both, isA<IrSplitProof>());
      expect((both! as IrSplitProof).iff, isFalse);
    });

    test('the generated Lean: by_contra, obtain h | h, bullets', () {
      final out = lean(source);
      // `h : ¬G` exactly (Batteries' `by_contra` would strip a `¬`).
      expect(
        out,
        contains('  refine Classical.byContradiction (fun hab => ?_)\n'),
      );
      expect(
        out,
        contains('  obtain h | h : (x ≥ (0 : ℝ)) ∨ (x < (0 : ℝ)) := by\n'),
      );
      expect(out, contains('  ·\n'));
      expect(out, contains('  refine ⟨?_, ?_⟩\n'));
    });

    test('`cases` needs a disjunction, `split` an ∧ or ↔ goal', () {
      String messages(String s) =>
          compileOne(s).diagnostics.map((d) => d.message).join('\n');
      expect(
        messages(
          'theorem t(x ∈ ℝ): x = x\n'
          'proof t:\n'
          '    cases h: x ≥ 0\n'
          '        left:\n'
          '            strategy automatic\n'
          '        right:\n'
          '            strategy automatic\n',
        ),
        contains("'cases' needs a disjunction"),
      );
      expect(
        messages(
          'theorem t(x ∈ ℝ): x = x\n'
          'proof t:\n'
          '    split\n'
          '        left:\n'
          '            strategy automatic\n'
          '        right:\n'
          '            strategy automatic\n',
        ),
        contains("'split' needs a goal `A ∧ B` or `A ↔ B`"),
      );
    });

    test('a structured proof with a search lifts the heartbeat limit', () {
      final out = lean(
        'theorem lemma1(x ∈ ℝ, h: x > 0): x ≥ 0\n'
        'proof lemma1: strategy automatic\n'
        'theorem t(x ∈ ℝ, h: x > 0): x ≥ 0 ∧ x ≥ 0\n'
        'proof t:\n'
        '    have half: x ≥ 0\n'
        '        strategy search\n'
        '    strategy automatic\n',
      );
      // A larger budget, finite: a runaway alternative still fails the
      // theorem.
      expect(out, contains('set_option maxHeartbeats 10000000 in\ntheorem t '));
    });

    test(
      'a Lean proof that opens by setting the limit sets its statement\'s',
      () {
        // Since 0.157.0: within the proof it would come after Lean has checked
        // the statement, which can be what takes long.
        final out = lean(
          'theorem t(n: ℕ): n = n\n'
          'proof t:\n'
          '    by: set_option maxHeartbeats 1000000 in rfl\n'
          'theorem s(n: ℕ): n = n\n'
          'proof s:\n'
          '    by: first | rfl | set_option maxHeartbeats 1000000 in rfl\n',
        );
        expect(
          out,
          contains('set_option maxHeartbeats 1000000 in\ntheorem t '),
        );
        // Only where the whole proof is under it.
        expect(out, isNot(contains('in\ntheorem s ')));
      },
    );

    test('`suppose` on a negated goal keeps the double negation', () {
      // `h : ¬¬(x < 0)`, as ProofLang states it, in the IR as in Lean.
      final c = compileOne(
        'theorem t(x ∈ ℝ, p: x > 0): ¬(x < 0)\n'
        'proof t:\n'
        '    suppose h\n'
        '    by: exact h (by intro hn; linarith)\n',
      );
      expectClean(c);
      final t = moduleNamed(c, 'M').decls.whereType<IrTheorem>().single;
      final step = (t.proof! as IrStructuredProof).steps.single as IrSuppose;
      final type = step.entry.binder.type;
      expect(type, isA<IrUnary>());
      expect((type as IrUnary).operand, isA<IrUnary>());
    });
  });

  group('the portfolio rewrites defined functions (0.29.0)', () {
    test('simp only by the defining equations, then ring', () {
      final out = lean(
        'theorem t(f, k: ℝ → ℝ, c, x ∈ ℝ, hk: ∀ y ∈ ℝ: k(y) = c * f(y), '
        'kx: k(x) = c * f(x)): k(x) = c * f(x)\n'
        'proof t: strategy automatic\n',
      );
      expect(out, contains('(intros; simp only [kx, hk] <;> ring; done)'));
    });

    test('no alternative without a defining equation', () {
      // `h` defines no function of the context: `x` is no function.
      final out = lean(
        'theorem t(x, y ∈ ℝ, h: x = y + 1): x = y + 1\n'
        'proof t: strategy automatic\n',
      );
      expect(out, isNot(contains('simp only [')));
    });

    test('an equation simp would loop on is left out', () {
      // `f(x) = f(-x)` mentions `f` again; `g = f` with `f = g` cycle. Each
      // would run `simp only` out of heartbeats, which `first` does not
      // catch. `hk` stays.
      final out = lean(
        'theorem t(f, g, k: ℝ → ℝ, x ∈ ℝ, heven: ∀ y ∈ ℝ: f(y) = f(-y), '
        'h₁: ∀ y ∈ ℝ: f(y) = g(y), h₂: ∀ y ∈ ℝ: g(y) = f(y), '
        'hk: ∀ y ∈ ℝ: k(y) = 2 * y): k(x) = 2 * x\n'
        'proof t: strategy automatic\n',
      );
      expect(out, contains('simp only [hk] <;> ring'));
    });

    test('a bounded ∀ is no definition', () {
      final out = lean(
        'theorem t(f: ℕ → ℕ, s: Set(ℕ), h: ∀ y ∈ s: f(y) = 0): f(0) = f(0)\n'
        'proof t: strategy automatic\n',
      );
      expect(out, isNot(contains('simp only [h]')));
    });
  });

  group(
    'integers: witnesses for ∣, claims with steps, substitution (0.30.0)',
    () {
      test('`use` gives the witness of a divisibility `a ∣ b`', () {
        final out = lean(
          'theorem t(a, b ∈ ℤ, h: a ∣ b): a ∣ -b\n'
          '\n'
          'proof t:\n'
          '    obtain k ∈ ℤ, hk: b = a * k\n'
          '    use -k\n'
          '    strategy automatic\n',
        );
        expect(out, contains('refine ⟨-k, ?_⟩'));
      });

      test('`use` on `2 ∣ n` reads the type off the right side', () {
        // The numeral `2` shows no type of its own: `n` does.
        final c = compileOne(
          'theorem t(n, k ∈ ℤ, h: n = 2 * k): 2 ∣ n\n'
          '\n'
          'proof t:\n'
          '    use k\n'
          '    strategy automatic\n',
        );
        expectClean(c);
      });

      test('`use` on `2 ∣ 2 * k` reads the type inside an operation', () {
        // Both sides lead with a numeral: `k`, the right operand, shows it.
        final c = compileOne(
          'theorem t(k ∈ ℤ): 2 ∣ 2 * k\n'
          '\n'
          'proof t:\n'
          '    use k\n'
          '    strategy automatic\n',
        );
        expectClean(c);
      });

      const nested =
          'theorem t(n ∈ ℤ, h: n % 2 = 0): ∃ k ∈ ℤ: n = 2 * k\n'
          '\n'
          'proof t:\n'
          '    have even: ∃ k ∈ ℤ: n = 2 * k\n'
          '        use n / 2\n'
          '        strategy automatic\n'
          '    strategy automatic\n';

      test('a claim proved by steps of its own parses and prints back', () {
        final r = parseString(nested);
        expect(r.diagnostics, isEmpty);
        final printed = const AstPrinter().printModule(r.module);
        expect(printed, nested);
        expect(parseString(printed).module, r.module);
      });

      test('the claim\'s steps reach Lean under its `have`', () {
        final out = lean(nested);
        expect(
          out,
          contains(
            'have even : ∃ k : ℤ, n = ((2 : ℤ) * k) := by\n'
            '    refine ⟨n / (2 : ℤ), ?_⟩',
          ),
        );
      });

      test('subst_vars, then ring, when a variable has an equation', () {
        final out = lean(
          'theorem t(a, b, c, k, m ∈ ℤ, hk: b = a * k, hm: c = b * m): c = a * (k * m)\n'
          'proof t: strategy automatic\n',
        );
        expect(out, contains('(intros; subst_vars; ring; done)'));
        // Last, after `field_simp`: a slow `ring` there times out only
        // goals that every other alternative failed.
        expect(
          out.indexOf('subst_vars'),
          greaterThan(out.indexOf('(intros; field_simp; done)')),
        );
      });

      test('in a structured proof, substitution still comes last', () {
        // Where the applied hypotheses come early (after `assumption`).
        final out = lean(
          'theorem t(a, b, k ∈ ℤ, hk: b = a * k): b = a * k\n'
          '\n'
          'proof t:\n'
          '    have h: b = a * k\n'
          '    strategy automatic\n',
        );
        final first = out.indexOf('subst_vars');
        expect(first, greaterThan(out.indexOf('(intros; field_simp; done)')));
        expect(first, greaterThan(out.indexOf('(intros; linarith; done)')));
      });

      test('no substitution without a variable side', () {
        // `a - b` is no variable, and `x = x + 0` mentions `x` on both sides.
        final out = lean(
          'theorem t(a, b, n, k, x ∈ ℤ, hk: a - b = n * k, hx: x = x + 0): a - b = n * k\n'
          'proof t: strategy automatic\n',
        );
        expect(out, isNot(contains('subst_vars')));
      });
    },
  );

  group('obtain in parts (0.28.0)', () {
    const source =
        'theorem t(f: ℝ → ℝ, h: ∃ d ∈ ℝ: d > 0 ∧ ∀ x ∈ ℝ: f(x) < d): ∃ d ∈ ℝ: d > 0\n'
        '\n'
        'proof t:\n'
        '    obtain d ∈ ℝ, pos: d > 0, below: ∀ x ∈ ℝ: f(x) < d\n'
        '    use d\n'
        '    strategy automatic\n';

    test('parses into its parts and prints back', () {
      final r = parseString(source);
      expect(r.diagnostics, isEmpty);
      final printed = const AstPrinter().printModule(r.module);
      expect(printed, contains('obtain d ∈ ℝ, pos: d > 0, below: ∀ x ∈ ℝ:'));
      expect(parseString(printed).module, r.module);
    });

    test('the claim is the parts\' ∧; each part joins the context', () {
      final c = compileOne(source);
      expectClean(c);
      final t = moduleNamed(c, 'M').decls.whereType<IrTheorem>().single;
      final ob = (t.proof! as IrStructuredProof).steps.first as IrObtain;
      expect(ob.hypotheses, ['pos', 'below']);
      expect(
        ob.statement.body,
        isA<IrBinary>().having((b) => b.op, 'op', IrBinaryOp.and),
      );
      // The second part sits after the first: shifted past it.
      expect(ob.parts, hasLength(2));
      expect(ob.parts[1], isA<IrQuant>());
    });

    test('Lean takes the ∧ apart in the pattern', () {
      expect(
        lean(source),
        contains(
          '  obtain ⟨d, pos, below⟩ : ∃ d : ℝ, (d > (0 : ℝ)) ∧ '
          '(∀ x : ℝ, f x < d) := by\n',
        ),
      );
    });

    test('a name repeated among the witness and the parts is an error', () {
      for (final names in ['a: n > 0, a: n < 5', 'n: n > 0, b: n < 5']) {
        final c = compileOne(
          'theorem t(h: ∃ n ∈ ℕ: n > 0 ∧ n < 5): 1 = 1\n'
          'proof t:\n'
          '    obtain n ∈ ℕ, $names\n'
          '    strategy automatic\n',
        );
        expect(
          errorCodes(c),
          contains(SemanticCodes.duplicateStepName.id),
          reason: names,
        );
      }
    });

    test('a part cannot name the parts before it', () {
      final c = compileOne(
        'theorem t(h: ∃ n ∈ ℕ: n > 0 ∧ n > 0): 1 = 1\n'
        'proof t:\n'
        '    obtain n ∈ ℕ, a: n > 0, b: a\n'
        '    strategy automatic\n',
      );
      // `a` alone is unknown: the only error.
      expect(errorCodes(c), [SemanticCodes.unknownName.id]);
      expect(c.diagnostics.map((d) => d.message).join(), contains("'a'"));
    });
  });

  group('intro, obtain and use (0.25.0)', () {
    const limit =
        'definition Tends(u: ℕ → ℝ, L ∈ ℝ) → Prop:\n'
        '    ∀ ε ∈ ℝ: ε > 0 → ∃ N ∈ ℕ: ∀ n ∈ ℕ: n ≥ N → |u(n) - L| < ε\n'
        '\n'
        'theorem t(u: ℕ → ℝ, a ∈ ℝ, hu: Tends(u, a)): Tends(u, a)\n'
        '\n'
        'proof t:\n'
        '    intro ε, hε\n'
        '    obtain N ∈ ℕ, hN: ∀ n ∈ ℕ: n ≥ N → |u(n) - a| < ε\n'
        '    use N\n'
        '    intro n, hn\n'
        '    have close: |u(n) - a| < ε\n'
        '    strategy automatic\n';

    test('round-trip through the canonical printer', () {
      final r = parseString(limit);
      expect(r.diagnostics, isEmpty);
      final printed = const AstPrinter().printModule(r.module);
      // The proof prints as written (the definition goes on one line).
      expect(printed, endsWith(limit.substring(limit.indexOf('proof t:'))));
      expect(parseString(printed).module, r.module);
    });

    test('the steps reach the IR, the goal they leave with them', () {
      final c = compileOne(limit);
      expectClean(c);
      final t = moduleNamed(c, 'M').decls.whereType<IrTheorem>().single;
      final p = t.proof! as IrStructuredProof;
      expect(p.steps.map((s) => s.runtimeType), [
        IrIntro,
        IrObtain,
        IrUse,
        IrIntro,
        IrHave,
      ]);
      expect((p.steps[0] as IrIntro).entries.map((e) => e.binder.name), [
        'ε',
        'hε',
      ]);
      // `intro` saw through `Tends` to its `∀ ε`; the obtain claim is an
      // `∃` of its own; the conclusion has a goal and an id of its own.
      expect((p.steps[1] as IrObtain).statement.kind, IrQuantKind.exists);
      expect(p.goal, isNotNull);
      expect(p.goalId, isNotNull);
    });

    test('the generated Lean has one tactic per step', () {
      final out = lean(limit);
      expect(out, contains('  intro ε hε\n'));
      expect(
        out,
        contains(
          '  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n : ℕ, (n ≥ N) → '
          '(|u n - a| < ε) := by\n',
        ),
      );
      expect(out, contains('  refine ⟨N, ?_⟩\n'));
      expect(out, contains('  intro n hn\n'));
      // The automatic portfolio applies a hypothesis too, right after
      // `assumption`: `apply_assumption only [h]` unfolds `Tends`.
      expect(
        out,
        contains(
          '      | (intros; assumption; done)\n'
          '      | (intros; apply_assumption only [hN] <;> first | '
          'assumption | linarith | omega | positivity | norm_num; done)\n',
        ),
      );
    });

    test('outside a structured proof, hypotheses are tried last', () {
      // The portfolio as in 0.24.0 first: an alternative before the one
      // that closed a goal could time out (not caught by `first`).
      final out = lean(
        'theorem t(p, q: Prop, hpq: p → q, hp: p): q\n'
        'proof t: strategy automatic\n',
      );
      printOnFailure(out);
      expect(
        out,
        contains(
          '    | (intros; aesop; done)\n'
          '    | (intros; apply_assumption only [hpq] <;> first | '
          'assumption | linarith | omega | positivity | norm_num; done)\n',
        ),
      );
    });

    test("a claim's span covers its indented justification", () {
      final r = parseString(
        'theorem t(n ∈ ℕ): n = n\n'
        'proof t:\n'
        '    have h: n = n\n'
        '        by: rfl\n'
        '    strategy automatic\n',
      );
      expect(r.diagnostics, isEmpty);
      final proof = r.module.declarations.whereType<ProofDecl>().single;
      final step = (proof.step as StructuredProof).steps.single;
      expect(step.span.text, contains('by: rfl'));
    });

    test('`intro` with nothing to introduce is an error', () {
      final c = compileOne(
        'theorem t(n ∈ ℕ): n = n\n'
        'proof t:\n'
        '    intro m\n'
        '    by: rfl\n',
      );
      expect(c.hasErrors, isTrue);
      expect(
        c.diagnostics.map((d) => d.message).join('\n'),
        contains("nothing to introduce as 'm'"),
      );
    });

    test('`use` needs an `∃` goal', () {
      final c = compileOne(
        'theorem t(n ∈ ℕ): n = n\n'
        'proof t:\n'
        '    use 0\n'
        '    by: rfl\n',
      );
      expect(c.hasErrors, isTrue);
      expect(
        c.diagnostics.map((d) => d.message).join('\n'),
        contains("'use' needs a goal `∃ x: P`"),
      );
    });

    test('`intro`, `obtain` and `use` stay ordinary names outside proofs', () {
      expectClean(
        compileOne(
          'definition suppose(n ∈ ℕ) → ℕ: n\n'
          'definition cases(n ∈ ℕ) → ℕ: n\n'
          'definition split(n ∈ ℕ) → ℕ: n\n',
        ),
      );
      expectClean(
        compileOne(
          'definition intro(n ∈ ℕ) → ℕ: n\n'
          'definition obtain(n ∈ ℕ) → ℕ: n\n'
          'definition use(n ∈ ℕ) → ℕ: n\n',
        ),
      );
    });
  });
}
