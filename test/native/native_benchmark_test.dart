// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:test/test.dart';

/// The automation benchmark built *without Lean* (`build --native`): per
/// module, the exact set of obligations ProofLang proves itself — each
/// proof checked by ProofLang's kernel and its statement linked back by
/// hash. No Lean is needed, so this runs everywhere.
void main() {
  /// Module → the obligations proved natively (everything else needs Lean).
  const native = <String, Set<String>>{
    'Automatic': {
      'add_zero_right',
      'succ_le_of_lt',
      'two_pow_ten',
      'and_swap',
      'from_hypothesis',
      'lt_of_lt_of_le_ints',
      'six_dvd_three_consecutive',
      'le_of_dvd_pos',
      // Since 0.16.0: a ring identity over ℤ, and ℝ (the ℝ snapshot).
      'square_of_sum',
      'square_nonneg',
      'le_trans_three',
      'mul_nonneg_of',
    },
    'Induction': {
      'gauss',
      'sum_odd_square',
      'pow2_pos',
      'sum_to_ge',
      'pow2_gt',
      'size_mirror',
      'mirror_mirror',
      'sum_to_mono',
      'pow2_ge_square',
    },
    'Simplify': {
      'triple_eq',
      'double_add_self',
      'triple_as_double',
      'double_add',
      'double_double',
      'double_sq',
      'double_ne_odd',
      'mul_comm_add_zero',
      'two_dvd_consecutive',
    },
    'Search': {
      'gauss_search',
      'sum_odd_search',
      'or_left',
      'le_double_succ',
      'pow2_pos_search',
      'pow2_ge_square_search',
      'exists_gt_three',
      'dvd_mul_succ',
      // Since 0.50.0: Mathlib's lemmas, from the snapshot by shape.
      'totient_prime_search',
      'prime_two_le_search',
      'coprime_symm_search',
    },
  };

  test('each module proves exactly its pinned obligations natively', () async {
    final tmp = Directory.systemTemp.createTempSync('prooflang_native_');
    addTearDown(() => tmp.deleteSync(recursive: true));
    for (final f in Directory('example/automation').listSync()) {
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
    // Stdout is exactly one JSON document (the summary goes to stderr).
    final json = jsonDecode(out.toString()) as Map;
    final records = (json['records'] as List).cast<Map<String, Object?>>();
    final readme = File('example/automation/README.md').readAsStringSync();
    for (final MapEntry(key: module, value: expected) in native.entries) {
      final prefix = 'Automation.$module.';
      final mine = [
        for (final r in records)
          if ((r['declaration'] as String).startsWith(prefix)) r,
      ];
      final verified = {
        for (final r in mine)
          if (r['status'] == 'verified')
            (r['declaration'] as String).substring(prefix.length),
      };
      expect(verified, expected, reason: module);
      // Natively proved means checked by ProofLang's kernel, fully linked.
      for (final r in mine.where((r) => r['status'] == 'verified')) {
        expect(r['checker'], 'prooflangKernel');
        expect(r['link'], 'hash');
      }
      expect(
        readme,
        contains(
          '`$module.prooflang` | ${_closedOf(module)} | ${mine.length} | '
          '${(100 * _closedOf(module) / mine.length).round()}% | '
          '${expected.length} |',
        ),
        reason: 'README row for $module',
      );
    }
    // The `Support` lemmas are hand-written `by:` blocks (no strategy, so
    // no README row): since 0.17.0 they run natively too.
    final support = {
      for (final r in records)
        if ((r['declaration'] as String).startsWith('Automation.Support.') &&
            r['status'] == 'verified')
          (r['declaration'] as String).substring('Automation.Support.'.length),
    };
    expect(support, {'double_eq', 'le_double', 'dvd_mul_of'});
  }, timeout: const Timeout(Duration(minutes: 5)));
}

/// What Lean closes per module (the existing pins of
/// `test/lean/automation_benchmark_test.dart`).
int _closedOf(String module) => switch (module) {
  'Automatic' => 10,
  'Induction' => 8,
  'Simplify' => 8,
  'Search' => 10,
  _ => 0,
};
