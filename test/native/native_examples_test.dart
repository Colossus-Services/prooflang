// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:test/test.dart';

/// The 20-module benchmark (`example/benchmark`) built *without Lean*
/// (`build --native`): the exact set of obligations ProofLang proves
/// itself, most of them hand-written `by:` blocks run by the native tactic
/// subset (`native_tactics.dart`). Each is checked by ProofLang's kernel
/// and linked back by hash.
void main() {
  /// Proved natively: all of them.
  const native = {
    // Since 0.20.0: a Group(G) instance parameter, through the classes.
    'GroupIdentityUnique.identity_is_unique',
    // Since 0.18.0: sets, a structure with `sqrt`.
    'Distance.distance_nonnegative',
    'SubsetTransitive.subset_transitive',
    'UnionCommutative.union_commutative',
    'IntersectionSubset.inter_subset_left',
    'EvenNumbers.four_is_even',
    'EvenNumbers.evens_closed_under_addition',
    'AdditionCommutative.addition_is_commutative',
    'MultiplicationDistributes.mul_distributes_over_add',
    'SquareNonnegative.square_is_nonnegative',
    'SumFirstNaturals.gauss_sum',
    'PositiveProduct.positive_product',
    'ModusPonens.modus_ponens',
    'DeMorgan.de_morgan_or',
    'Contrapositive.contrapositive',
    'QuantifierDuality.not_exists_iff_forall_not',
    'ExcludedMiddle.double_negation',
    'CompositionAssociative.composition_is_associative',
    'InjectiveComposition.injective_comp',
    'IdentityFunction.identity_left',
    'Monoid.NatAddMonoid.associative',
    'Monoid.NatAddMonoid.left_unit',
    'Monoid.NatAddMonoid.right_unit',
  };

  test('the ProofLang project: all of it, natively', () async {
    // `example/prooflang_project`: logic, sets (`unfold … at *`, `∅`) and
    // a Group (`inv_inv` with its instance synthesized).
    final tmp = Directory.systemTemp.createTempSync('prooflang_project_');
    addTearDown(() => tmp.deleteSync(recursive: true));
    final source = Directory('example/prooflang_project');
    for (final f in source.listSync(recursive: true)) {
      if (f is File &&
          (f.path.endsWith('.prooflang') || f.path.endsWith('.toml'))) {
        final rel = f.path.substring(source.path.length + 1);
        File('${tmp.path}/$rel')
          ..createSync(recursive: true)
          ..writeAsBytesSync(f.readAsBytesSync());
      }
    }
    final out = StringBuffer();
    await runCli(
      ['build', tmp.path, '--native', '--format', 'json'],
      out: out,
      err: StringBuffer(),
    );
    final json = jsonDecode(out.toString()) as Map;
    final records = (json['records'] as List).cast<Map<String, Object?>>();
    expect(records, hasLength(4));
    for (final r in records) {
      expect(r['status'], 'verified', reason: '${r['declaration']}');
      expect(r['link'], 'hash');
    }
  }, timeout: const Timeout(Duration(minutes: 5)));

  /// The `build --native` records of the example project in [directory]
  /// (its `.prooflang` files, copied to a temporary directory so the
  /// build's outputs stay out of the repository). For the Euclid and
  /// Euler tests.
  Future<List<Map<String, Object?>>> nativeRecords(String directory) async {
    final tmp = Directory.systemTemp.createTempSync('prooflang_example_');
    addTearDown(() => tmp.deleteSync(recursive: true));
    for (final f in Directory(directory).listSync()) {
      if (f is File && f.path.endsWith('.prooflang')) {
        f.copySync('${tmp.path}/${f.uri.pathSegments.last}');
      }
    }
    final out = StringBuffer();
    await runCli(
      ['build', tmp.path, '--native', '--format', 'json'],
      out: out,
      err: StringBuffer(),
    );
    final json = jsonDecode(out.toString()) as Map;
    return (json['records'] as List).cast<Map<String, Object?>>();
  }

  /// Checks that [records] are the [expected] and [needLean] declarations:
  /// each of [expected] verified by ProofLang's kernel and linked by hash,
  /// each of [needLean] not proved natively (since 0.41.0: an example with
  /// a proof only Lean runs).
  void expectNative(
    List<Map<String, Object?>> records,
    Set<String> expected, {
    Set<String> needLean = const {},
  }) {
    expect(
      {for (final r in records) r['declaration']},
      {...expected, ...needLean},
    );
    for (final r in records) {
      if (needLean.contains(r['declaration'])) {
        expect(r['status'], isNot('verified'), reason: '${r['declaration']}');
        continue;
      }
      expect(r['status'], 'verified', reason: '${r['declaration']}');
      expect(r['checker'], 'prooflangKernel');
      expect(r['link'], 'hash');
    }
  }

  /// [expectNative] with every record verified natively.
  void expectAllNative(
    List<Map<String, Object?>> records,
    Set<String> expected,
  ) => expectNative(records, expected);

  test('Euclid: all of it, natively', () async {
    // `example/lean_to_prooflang/euclid`: Euclid's theorem and its lemmas,
    // their Lean tactic proofs run natively (`have`, `rcases`, `rw … at`,
    // `induction … using Nat.strongRecOn`, …). Since 0.21.0 also the
    // automated module's claims that chain implications (modus ponens, a
    // case split on `p ≤ n → p = 1`, a witness from `∃`).
    expectAllNative(await nativeRecords('example/lean_to_prooflang/euclid'), {
      'Euclid.factorial_pos',
      'Euclid.dvd_factorial',
      'Euclid.exists_prime_factor',
      'Euclid.euclid',
      'Euclid.prime_iff',
      'Euclid.euclid_mathlib',
      'EuclidAutomated.prime_iff',
      'EuclidAutomated.exists_prime_factor',
      'EuclidAutomated.prime_factor_large',
      'EuclidAutomated.euclid',
      'EuclidAutomated.euclid_mathlib',
      'Imported.exists_infinite_primes',
    });
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Euler: all of it, natively', () async {
    // `example/lean_to_prooflang/euler` (since 0.21.0): `Finset` filters,
    // images and products, their decidability as Lean picks it, `calc`
    // over congruences, `conv_rhs`, `strategy search`, and Mathlib's
    // group-theoretic `Nat.ModEq.pow_totient`, its proof in the snapshot.
    expectAllNative(await nativeRecords('example/lean_to_prooflang/euler'), {
      for (final m in ['Euler', 'EulerAutomated'])
        for (final t in [
          'mul_mod_mem',
          'mul_mod_injective',
          'image_mul_mod',
          'prod_mul_mod',
          'prod_coprime',
          'euler',
          'totient_prime',
          'fermat',
        ])
          '$m.$t',
      'Imported.pow_totient',
      'Bridge.euler_mathlib',
    });
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Inequalities: all of it, natively', () async {
    // `example/lean_to_prooflang/inequalities` (since 0.22.0): ring
    // identities and linear and nonlinear inequalities over ℝ, by
    // ProofLang's own `ring` and `linarith` (v0.21.0 proved 2 of the 26:
    // the two `a * b > 0`, by `mul_pos`).
    expectAllNative(
      await nativeRecords('example/lean_to_prooflang/inequalities'),
      {
        for (final m in ['Inequalities', 'InequalitiesAutomated'])
          for (final t in [
            'square_of_sum',
            'difference_of_squares',
            'cube_of_sum',
            'linear_bound',
            'strict_chain',
            'linear_system',
            'no_such_number',
            'two_mul_le_add_sq',
            'four_mul_le_sq_add',
            'sum_of_squares',
            'product_positive',
            'square_plus_one',
            'monotone_sum',
          ])
            '$m.$t',
        // Since 0.43.0: comparisons with quotients.
        for (final t in [
          'negative_denominator',
          'nested_denominators',
          'product_denominator',
          'quotient_hypothesis',
          'quotient_with_power',
        ])
          'InequalitiesAutomated.$t',
      },
    );
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Limits: all of it, natively', () async {
    // `example/lean_to_prooflang/limits` (since 0.23.0): ε–N limits of
    // real sequences, with `|x|`, casts ℕ → ℝ, `max`, `ε / 2` and
    // `1 / (n + 1)` (v0.22.0 proved none of the 6). Since 0.25.0 also the
    // automated module: `intro`, `obtain`, `use` and `strategy automatic`,
    // hypotheses applied, `strategy search` finding the module's lemmas.
    expectAllNative(await nativeRecords('example/lean_to_prooflang/limits'), {
      for (final t in [
        'const_converges',
        'add_converges',
        'limit_unique',
        'eventually_bounded',
        'squeeze',
        'inv_succ_converges',
      ])
        'Limits.$t',
      for (final t in [
        'triangle',
        'below_of_abs',
        'above_of_abs',
        'abs_of_bounds',
        'const_converges',
        'add_converges',
        'eventually_bounded',
        'squeeze',
        // Since 0.26.0: `suppose`, `cases` and `split`.
        'gap',
        'triangle_sub',
        'sign_cases',
        'limit_unique',
        'square_nonneg',
        'abs_bounds',
      ])
        'LimitsAutomated.$t',
    });
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Continuity: all of it, natively', () async {
    // `example/lean_to_prooflang/continuity` (since 0.27.0): ε–δ continuity
    // with `min(δ₁, δ₂)`, `|p · q|`, a quotient by `|m| + 1`, and Lean's
    // `rw …; ring` after a `by` (v0.26.0 proved 9 of the 13).
    expectAllNative(
      await nativeRecords('example/lean_to_prooflang/continuity'),
      {
        for (final m in ['Continuity', 'ContinuityAutomated'])
          for (final t in [
            'const_continuous',
            'id_continuous',
            'linear_continuous',
            'add_continuous',
            'comp_continuous',
            'positive_near',
          ])
            '$m.$t',
        'ContinuityAutomated.triangle',
      },
    );
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Derivatives: all of it, natively', () async {
    // `example/lean_to_prooflang/derivatives` (since 0.29.0): ε–δ
    // difference quotients, divided by `x - a` known only nonzero;
    // `field_simp`, `ring` over quotients, `zero_div` and `div_self`, and
    // functions rewritten by their defining equations. Since 0.35.0 also
    // the product rule (its last `linarith` in a context of thirty facts),
    // continuity, and the affine chain rule; the automated product rule
    // with no triangle inequality cited.
    expectAllNative(
      await nativeRecords('example/lean_to_prooflang/derivatives'),
      {
        for (final m in ['Derivatives', 'DerivativesAutomated'])
          for (final t in [
            'const_deriv',
            'id_deriv',
            'linear_deriv',
            'square_deriv',
            'add_deriv',
            'scalar_deriv',
            'deriv_continuous',
            'mul_deriv',
          ])
            '$m.$t',
        'Derivatives.deriv_bounded',
        'Derivatives.comp_affine_deriv',
        'DerivativesAutomated.nonzero',
      },
    );
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Integers: all of it, natively', () async {
    // `example/lean_to_prooflang/integers` (since 0.30.0): `∣`, `/` and `%`
    // at ℤ, witnesses given and taken apart, variables replaced by their
    // equations, equations combined, and a remainder's cases (v0.29.0
    // proved 3 of the 13; the automated module did not compile).
    expectAllNative(await nativeRecords('example/lean_to_prooflang/integers'), {
      for (final m in ['Integers', 'IntegersAutomated'])
        for (final t in [
          'dvd_neg',
          'dvd_trans',
          'dvd_combination',
          'even_or_odd',
          'even_add',
          'odd_mul',
          'square_sub_even',
          'mod_bounds',
          'congruent_add',
          'congruent_mul',
        ])
          '$m.$t',
      'Integers.div_add_mod',
      'Integers.congruent_pow',
      'Integers.bezout',
      // Since 0.31.0, by an `induction` step.
      'IntegersAutomated.congruent_pow',
    });
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('induction with a cast to ℤ needs no Mathlib snapshot', () async {
    // `↑n` at ℤ becomes `↑k + 1` in the `succ` case, as at ℝ; at ℤ the two
    // are one by unfolding, so no ℝ helper is needed (since 0.31.0).
    final tmp = Directory.systemTemp.createTempSync('prooflang_induction_');
    addTearDown(() => tmp.deleteSync(recursive: true));
    File('${tmp.path}/Casts.prooflang').writeAsStringSync(
      'module Casts\n'
      '\n'
      'theorem cancel(a ∈ ℤ, n ∈ ℕ): a + n - n = a\n'
      '\n'
      'proof cancel:\n'
      '    induction n\n'
      '        zero:\n'
      '            strategy automatic\n'
      '        succ k, ih:\n'
      '            strategy automatic\n',
    );
    expectAllNative(await nativeRecords(tmp.path), {'Casts.cancel'});
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Recursion: all of it, natively', () async {
    // `example/lean_to_prooflang/recursion` (since 0.32.0): strong
    // induction (`Nat.strongRecOn`, as tactics and as `induction n strong,
    // ih:`), Fibonacci by course-of-values recursion, and a prime factor of
    // every number from 2 on without Mathlib.
    expectAllNative(
      await nativeRecords('example/lean_to_prooflang/recursion'),
      {
        for (final m in ['Recursion', 'RecursionAutomated'])
          for (final t in [
            'fib_pos',
            'fib_lt',
            'fib_sum',
            // Since 0.33.0: ℕ division natively.
            'odd_part',
            'prime_factor',
          ])
            '$m.$t',
      },
    );
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Completeness: all of it, natively', () async {
    // `example/lean_to_prooflang/completeness` (since 0.36.0): Mathlib's
    // `sSup` by `extern Sup = sSup`, compiled to the snapshot's `@sSup ℝ
    // inst`, its lemmas at ℝ, and a monotone bounded sequence's limit.
    // Since 0.41.0 also `sInf` and `iSup` by their externs. Since 0.44.0
    // `√2` as a supremum too: its tactic proof's `show` goes through a
    // set's definition (by definitional equality), `∀ x ∈ Below2` is a
    // bounded binder, and `sSup` is `SupSet.sSup`.
    expectAllNative(
      await nativeRecords('example/lean_to_prooflang/completeness'),
      {
        for (final t in [
          'sup_bounds',
          'sup_least',
          'sup_approx',
          'sup_between',
          'value_mem',
          'values_nonempty',
          'values_bounded',
          'monotone_converges',
          'inf_bounds',
          'inf_greatest',
          'value_le_supseq',
          'supseq_values',
          'sqrt_two_sup',
        ])
          'Completeness.$t',
        'CompletenessAutomated.sup_between',
        'CompletenessAutomated.inf_between',
        'CompletenessAutomated.monotone_converges',
      },
    );
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Sequences: all of it, natively', () async {
    // `example/lean_to_prooflang/sequences` (since 0.42.0): Cauchy
    // sequences and the geometric series, its closed form by induction
    // (an atom's value substituted), `rⁿ ≥ 0`, its quotients' identities,
    // and a sequence given as `λ n ↦ …` taken at an index. Since 0.45.0
    // also a Cauchy (and a convergent) sequence bounded, by the largest of
    // its first terms: `max` facts, `¬ n < N` read as `n ≥ N`, `k < 0`
    // absurd, `k < m ∨ k = m`, and a variable substituted.
    expectAllNative(
      await nativeRecords('example/lean_to_prooflang/sequences'),
      {
        for (final t in [
          'convergent_cauchy',
          'cauchy_eventually_bounded',
          'le_maxAbs',
          'cauchy_bounded',
          'convergent_bounded',
          'geom_closed',
          'pow_tendsto_zero',
          'geom_converges',
        ])
          'Sequences.$t',
        for (final t in [
          'convergent_cauchy',
          'cauchy_eventually_bounded',
          'le_maxAbs',
          'cauchy_bounded',
          'convergent_bounded',
          'geom_closed',
          'geom_converges',
        ])
          'SequencesAutomated.$t',
      },
    );
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Series: all of it, natively', () async {
    // `example/lean_to_prooflang/series` (since 0.46.0): finite sums over
    // `range(n)` at ℝ, `Finset.sum_range_succ` and `sum_range_zero` as the
    // snapshot's ℝ instances and as facts (and values) for the closers,
    // casts compared as the naturals, and `apply`'s premises β-reduced.
    expectAllNative(await nativeRecords('example/lean_to_prooflang/series'), {
      for (final t in [
        'telescope',
        'geom_sum',
        'partial_fractions',
        'partial_mono',
        'partial_le',
        'comparison_bounded',
        'fractions_converge',
      ])
        'Series.$t',
      for (final t in [
        'telescope',
        'geom_sum',
        'partial_le',
        'comparison_bounded',
      ])
        'SeriesAutomated.$t',
    });
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Trees: all of it, natively', () async {
    // `example/lean_to_prooflang/trees` (since 0.34.0): structural
    // induction on user-defined types (binary trees, lists of naturals), as
    // tactics on their recursors and as `induction t` steps.
    expectAllNative(await nativeRecords('example/lean_to_prooflang/trees'), {
      for (final m in ['Trees', 'TreesAutomated'])
        for (final t in [
          'leaves_size',
          'mirror_mirror',
          'size_mirror',
          'length_append',
          'append_nil',
          'append_assoc',
        ])
          '$m.$t',
    });
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Families: all of it, natively', () async {
    // `example/lean_to_prooflang/families` (since 0.48.0): indexed
    // families, a `match` on a vector compiled to its recursor, and
    // induction on a vector or a rule's derivation with its indices
    // generalized, as tactics and as `strategy induction`. Since 0.54.0: a
    // written-out vector's inferred lengths, a match at the index `n + 1`,
    // and `cases` at the index 1.
    expectAllNative(await nativeRecords('example/lean_to_prooflang/families'), {
      for (final m in ['Families', 'FamiliesAutomated'])
        for (final t in [
          'length_eq',
          'total_le',
          'le_of_le',
          'le_add',
          'even_ne_one',
          'length_two',
          'head_cons',
        ])
          '$m.$t',
      'Families.one_cons',
    });
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Branching: all of it, natively', () async {
    // `example/lean_to_prooflang/branching` (since 0.49.0): a reflexive
    // type, a `match` on it whose recursive call through a function field
    // is that field's hypothesis applied, and induction whose hypothesis
    // at a limit holds of every child.
    expectAllNative(
      await nativeRecords('example/lean_to_prooflang/branching'),
      {
        for (final m in ['Branching', 'BranchingAutomated'])
          for (final t in [
            'add_zero',
            'finite_double',
            'size_double',
            'finite_add',
            'size_add',
          ])
            '$m.$t',
      },
    );
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Roses: all of it, natively', () async {
    // `example/lean_to_prooflang/roses` (since 0.56.0): a nested type
    // (`Rose` inside `Seq(Rose)`), definitions and theorems in pairs over
    // it and its sequences, by the recursor's motive per nested
    // occurrence; as tactics and as `strategy induction`.
    expectAllNative(await nativeRecords('example/lean_to_prooflang/roses'), {
      for (final m in ['Roses', 'RosesAutomated'])
        for (final t in [
          'size_pos',
          'size_bump',
          'sizes_bumps',
          'total_bump',
          'totals_bumps',
        ])
          '$m.$t',
    });
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Lists: all of it, natively', () async {
    // `example/lean_to_prooflang/lists` (since 0.59.0): `match` on
    // ProofLang's `List` by `nil` and `cons` (Lean's `List.rec`, at its
    // two universes), and a nested type with a parameter through it
    // (`Rose(α)` inside `List(Rose(α))`), the block's recursor at `ℕ`; as
    // tactics (`induction xs with`, mutual `match` blocks) and as `strategy
    // induction`.
    expectAllNative(await nativeRecords('example/lean_to_prooflang/lists'), {
      for (final m in ['Lists', 'ListsAutomated'])
        for (final t in [
          'len_double',
          // Since 0.62.0: a match that does not recurse, on a nested type,
          // and a mutual pair generic in the labels.
          'root_bump',
          'count_leaf',
          if (m == 'Lists') 'size_pos',
          'size_bump',
          'sizes_bumps',
          'total_bump',
          'totals_bumps',
          // Since 0.66.0: mutual theorems generic in the labels (`α`
          // shared, and passed on by the calls); since 0.68.0 by `strategy
          // induction` too.
          'count_copy',
          'counts_copies',
        ])
          '$m.$t',
    });
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Forests: all of it, natively', () async {
    // `example/lean_to_prooflang/forests` (since 0.53.0): mutual types and
    // definitions (each compiled to the block recursor), and mutual
    // induction, the group's statements its motives. Since 0.55.0 the
    // tactic module too: a `match` on a project type is `cases`, and in a
    // mutual group a block's call of its sibling on a field is that
    // field's hypothesis.
    expectAllNative(await nativeRecords('example/lean_to_prooflang/forests'), {
      for (final m in ['Forests', 'ForestsAutomated'])
        for (final t in [
          'size_double',
          'sizeF_doubleF',
          'sum_double',
          'sumF_doubleF',
          'size_pos',
          'sizeF_nonneg',
          'sum_le',
          'sumF_le',
        ])
          '$m.$t',
    });
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('Sums: all of it, natively', () async {
    // `example/lean_to_prooflang/sums` (since 0.31.0): proofs by induction,
    // as Lean tactic blocks and as `induction` steps; sums defined by
    // recursion, powers of two, and Bernoulli's inequality over ℝ (its
    // `succ` case with `↑(k + 1)` as `↑k + 1`).
    expectAllNative(await nativeRecords('example/lean_to_prooflang/sums'), {
      for (final m in ['Sums', 'SumsAutomated'])
        for (final t in [
          'gauss',
          'odd_sum',
          'square_sum',
          'geometric_sum',
          'lt_two_pow',
          'bernoulli',
        ])
          '$m.$t',
    });
  }, timeout: const Timeout(Duration(minutes: 5)));

  test('proves exactly its pinned obligations natively', () async {
    final tmp = Directory.systemTemp.createTempSync('prooflang_examples_');
    addTearDown(() => tmp.deleteSync(recursive: true));
    for (final f in Directory('example/benchmark').listSync()) {
      if (f is File && f.path.endsWith('.prooflang')) {
        f.copySync('${tmp.path}/${f.uri.pathSegments.last}');
      }
    }
    final out = StringBuffer();
    await runCli(
      ['build', tmp.path, '--native', '--format', 'json'],
      out: out,
      err: StringBuffer(),
    );
    final json = jsonDecode(out.toString()) as Map;
    final records = (json['records'] as List).cast<Map<String, Object?>>();
    final verified = {
      for (final r in records)
        if (r['status'] == 'verified')
          (r['declaration'] as String).substring('Benchmark.'.length),
    };
    expect(verified, native);
    for (final r in records.where((r) => r['status'] == 'verified')) {
      expect(r['checker'], 'prooflangKernel');
      expect(r['link'], 'hash');
    }
  }, timeout: const Timeout(Duration(minutes: 5)));
}
