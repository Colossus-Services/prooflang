// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
@TestOn('vm')
library;

import 'dart:convert';
import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:test/test.dart';

/// `verify --incremental` (since 0.67.0) against real Lean: a theorem an
/// earlier build verified, unchanged since, is not proved again (its
/// record is reused); an edited proof is; a failed one is never reused;
/// and a theorem citing a reused one is checked against that one's axioms.
void main() {
  String? skip;
  try {
    hostMathlibLocator().locate();
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  // `c` cites `a`: with `a` reused, Lean reports the stub among c's axioms.
  // [aLast] declares `a` after `c` instead (where `c` cannot cite it).
  String source({
    String aProof = 'simp',
    String bProof = 'simp',
    String cProof = 'exact (a (n + 0)).trans (a n)',
    bool aLast = false,
  }) {
    final a =
        '''
theorem a(n ∈ ℕ): n + 0 = n

proof a:
    by: $aProof
''';
    return '''
module Inc

${aLast ? '' : a}
theorem b(n ∈ ℕ): 0 + n = n

proof b:
    by: $bProof

theorem c(n ∈ ℕ): n + 0 + 0 = n

proof c:
    by: $cProof

${aLast ? a : ''}''';
  }

  group('verify --incremental', skip: skip, () {
    late Directory dir;
    setUp(() => dir = Directory.systemTemp.createTempSync('prooflang_inc_'));
    tearDown(() => dir.deleteSync(recursive: true));

    /// Writes [text] as the module and verifies incrementally: each
    /// theorem's record (by short name) and whether the run succeeded.
    Future<(Map<String, Map<String, Object?>>, bool)> verify(
      String text,
    ) async {
      File('${dir.path}/Inc.prooflang').writeAsStringSync(text);
      final out = StringBuffer();
      final code = await runCli(
        ['verify', '--incremental', '--format', 'json', dir.path],
        out: out,
        err: out,
      );
      final json = '$out'.substring('$out'.indexOf('{\n'));
      final records = (jsonDecode(json) as Map)['records'] as List;
      return (
        {
          for (final r in records.cast<Map<String, Object?>>())
            (r['declaration'] as String).split('.').last: r,
        },
        code == 0,
      );
    }

    test('reuses what did not change, and only that', () async {
      final (first, ok1) = await verify(source());
      expect(ok1, isTrue, reason: '$first');
      expect(first.values.where((r) => r['reused'] == true), isEmpty);

      // Nothing changed: all three reused.
      final (second, ok2) = await verify(source());
      expect(ok2, isTrue);
      expect(second.values.every((r) => r['reused'] == true), isTrue);

      // b's proof edited: b proved again, a and c reused.
      final (third, ok3) = await verify(source(bProof: 'omega'));
      expect(ok3, isTrue);
      expect(third['b']!['reused'], isNull);
      expect(third['a']!['reused'], isTrue);
      expect(third['c']!['reused'], isTrue);

      // c's proof edited: proved again while `a` is reused, so `a` is an
      // axiom of the generated Lean; c's axioms are a's, not the stub.
      final (fourth, ok4) = await verify(
        source(bProof: 'omega', cProof: 'rw [a (n + 0)]; exact a n'),
      );
      expect(ok4, isTrue, reason: '$fourth');
      expect(fourth['c']!['reused'], isNull);
      expect(fourth['c']!['status'], 'verified');
      expect(
        (fourth['c']!['axioms'] as List).where((x) => '$x'.endsWith('.a')),
        isEmpty,
      );
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('a theorem citing one whose proof broke is proved again', () async {
      final (_, ok1) = await verify(source());
      expect(ok1, isTrue);
      // `a` now uses `sorry`: `c`, which cites it, must not keep its
      // earlier verdict (a full build fails it: `sorryAx` through `a`).
      final (second, ok2) = await verify(source(aProof: 'sorry'));
      expect(ok2, isFalse);
      expect(second['a']!['status'], 'failed');
      expect(second['c']!['reused'], isNull);
      expect(second['c']!['status'], 'failed');
      // `b` cites nothing that changed: reused.
      expect(second['b']!['reused'], isTrue);
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('…cited unquoted by a reserved word too (0.134.0)', () async {
      // Declared `«lemma»`; `Inc.lemma` in a proof is the same name, which
      // the key of `citing` has to follow.
      String text(String proof) =>
          '''
module Inc

theorem lemma(n ∈ ℕ): n + 0 = n

proof lemma:
    by: $proof

theorem citing(n ∈ ℕ): n + 0 = n

proof citing:
    by: exact Inc.lemma n
''';
      final (first, ok1) = await verify(text('simp'));
      expect(ok1, isTrue, reason: '$first');
      final (second, ok2) = await verify(text('sorry'));
      expect(ok2, isFalse);
      expect(second['citing']!['reused'], isNull);
      expect(second['citing']!['status'], 'failed');
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('moving a theorem proves again what may cite it', () async {
      final (_, ok1) = await verify(source());
      expect(ok1, isTrue);
      // `a` after `c`: `c` cannot cite it any more (a full build fails it).
      final (second, ok2) = await verify(source(aLast: true));
      expect(ok2, isFalse);
      expect(second['c']!['reused'], isNull);
      expect(second['c']!['status'], 'failed');
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('a mutual group is reused whole, and proved again whole', () async {
      // Since 0.70.0: a group's key covers every member's lines.
      String group({String countsProof = 'strategy induction(on = ks)'}) =>
          '''
module Inc

inductive Rose(α: Type):
    node(label: α, kids: List(Rose(α)))

mutual definition count(α: Type, r: Rose(α)) → ℕ:
    match r:
        node(_, ks) ↦ counts(α, ks) + 1

mutual definition counts(α: Type, ks: List(Rose(α))) → ℕ:
    match ks:
        nil ↦ 0
        cons(r, rest) ↦ count(α, r) + counts(α, rest)

mutual theorem count_pos(α: Type, r: Rose(α)): 0 < count(α, r)

mutual theorem counts_nonneg(α: Type, ks: List(Rose(α))): 0 ≤ counts(α, ks)

proof count_pos: strategy induction(on = r)

proof counts_nonneg: $countsProof

theorem after(n ∈ ℕ): n + 0 = n

proof after:
    by: simp
''';
      final (first, ok1) = await verify(group());
      expect(ok1, isTrue, reason: '$first');
      final (second, ok2) = await verify(group());
      expect(ok2, isTrue, reason: '$second');
      expect(second.values.every((r) => r['reused'] == true), isTrue);
      // One member's proof edited: both members proved again; the theorem
      // after them, citing neither, still reused.
      final (third, ok3) = await verify(
        group(countsProof: 'by: exact Nat.zero_le _'),
      );
      expect(ok3, isTrue, reason: '$third');
      expect(third['count_pos']!['reused'], isNull);
      expect(third['counts_nonneg']!['reused'], isNull);
      expect(third['after']!['reused'], isTrue);
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('a searched theorem is proved again once, through its replay', () {
      // The second build replays the script the search found: text Lean
      // has not compiled, so it is proved (a script may not replay); the
      // third reuses it. A verdict is kept only at text Lean compiled.
      const searched = '''
module Inc

theorem searched(n ∈ ℕ): n + 0 = n

proof searched: strategy search(depth = 2, timeout = 20s)
''';
      return () async {
        final (first, ok1) = await verify(searched);
        expect(ok1, isTrue, reason: '$first');
        expect(first['searched']!['reused'], isNull);
        final (second, ok2) = await verify(searched);
        expect(ok2, isTrue, reason: '$second');
        expect(second['searched']!['reused'], isNull);
        final (third, ok3) = await verify(searched);
        expect(ok3, isTrue, reason: '$third');
        expect(third['searched']!['reused'], isTrue);
      }();
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('a failed proof is never reused', () async {
      // `0 + n = n` is no `rfl` (Nat's addition recurses on the right).
      final (first, ok1) = await verify(source(bProof: 'rfl'));
      expect(ok1, isFalse);
      expect(first['b']!['status'], 'failed');
      final (second, ok2) = await verify(source(bProof: 'rfl'));
      expect(ok2, isFalse);
      expect(second['b']!['status'], 'failed');
      expect(second['b']!['reused'], isNull);
      // The others were verified the first time, and are reused now.
      expect(second['a']!['reused'], isTrue);
    }, timeout: const Timeout(Duration(minutes: 10)));
  });
}
