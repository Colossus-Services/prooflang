// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
@Timeout(Duration(minutes: 5))
library;

import 'dart:convert';
import 'dart:io';

import 'package:path/path.dart' as p;
import 'package:prooflang/src/cli/cli.dart';
import 'package:test/test.dart';

/// `prooflang find` (since 0.58.0) over a project, without Lean;
/// `test/lean/find_lean_test.dart` searches a Mathlib module.
void main() {
  late Directory tmp;
  setUp(() => tmp = Directory.systemTemp.createTempSync('prooflang_find_'));
  tearDown(() => tmp.deleteSync(recursive: true));

  const fixture = 'test/fixtures/find';

  Future<(int, String, String)> run(List<String> args) async {
    final out = StringBuffer(), err = StringBuffer();
    final code = await runCli(args, out: out, err: err);
    return (code, '$out', '$err');
  }

  /// `find PATTERN PATH --format json`: the matches' declarations, each to
  /// its entry.
  Future<Map<String, Map<String, Object?>>> found(
    String pattern, [
    String path = fixture,
  ]) async {
    final (code, out, err) = await run([
      'find',
      pattern,
      path,
      '--format',
      'json',
    ]);
    expect(code, 0, reason: err);
    final json = jsonDecode(out) as Map<String, Object?>;
    return {
      for (final m in (json['matches'] as List).cast<Map<String, Object?>>())
        m['declaration'] as String: m,
    };
  }

  test('a pattern with holes finds the theorems that contain it', () async {
    final m = await found('_ ∣ _ * _');
    expect(m.keys, {'M.dvd_mul', 'M.from_dvd'});
    expect(m['M.dvd_mul']!['matched'], {'in': 'goal'});
    expect(m['M.dvd_mul']!['statement'], 'a: ℕ, b: ℕ ⊢ a ∣ a * b');
    expect(m['M.dvd_mul']!['id'], startsWith('pl1:'));
    expect(m['M.dvd_mul']!['lastBuild'], {'status': 'unbuilt'});
    // `from_dvd`'s goal is a sum: only its hypothesis matches.
    expect(m['M.from_dvd']!['matched'], {'in': 'hypothesis', 'name': 'h'});
  });

  test('a bound variable\'s name does not matter', () async {
    // `plain` is stated of `n`; `_ + 0` matches whatever it is called.
    expect((await found('_ + 0 = _')).keys, {'M.plain'});
    expect(await found('_ * _ = _'), isEmpty);
  });

  test('a numeral matches at any type', () async {
    File(p.join(tmp.path, 'R.prooflang')).writeAsStringSync(
      'module R\n\ntheorem pos(a, b ∈ ℝ, h: a > 0, k: b > 0): a * b > 0\n',
    );
    // The pattern's `0` is at no type; the theorem's is real.
    expect((await found('_ * _ > 0', tmp.path)).keys, {'R.pos'});
  });

  test('a type a numeral fixes is at any type too', () async {
    // `{0, 1}`'s element type is the numerals': real here, none in the
    // pattern.
    File(p.join(tmp.path, 'S.prooflang')).writeAsStringSync(
      'module S\n\ntheorem inset(x ∈ ℝ, h: x ∈ {0, 1}): x * x = x\n',
    );
    expect((await found('_ ∈ {0, 1}', tmp.path)).keys, {'S.inset'});
  });

  test('a match in a variable\'s type says so', () async {
    File(p.join(tmp.path, 'V.prooflang'))
        .writeAsStringSync('module V\n\ntheorem t(s ∈ Set(ℕ × ℕ)): s = s\n');
    final m = await found('_ × _', tmp.path);
    expect(m['V.t']!['matched'], {'in': 'variable', 'name': 's'});
  });

  test('every `_` of a pattern is a hole, under a binder `_` too', () async {
    File(p.join(tmp.path, 'E.prooflang')).writeAsStringSync(
      'module E\n\n'
      'definition f(n ∈ ℕ) → ℕ: n + 1\n\n'
      'theorem t: ∃ x ∈ ℕ: f(x) > 0\n',
    );
    // The second `_` is no reference to the bound `_`: it matches `f(x)`.
    expect((await found('∃ _ ∈ ℕ: _ > 0', tmp.path)).keys, {'E.t'});
  });

  test('projects whose scope lacks the pattern\'s names are skipped', () async {
    final a = Directory(p.join(tmp.path, 'a'))..createSync();
    final b = Directory(p.join(tmp.path, 'b'))..createSync();
    File(p.join(a.path, 'prooflang.toml')).writeAsStringSync('');
    File(p.join(b.path, 'prooflang.toml')).writeAsStringSync('');
    File(p.join(a.path, 'A.prooflang')).writeAsStringSync(
      'module A\n\ndefinition double(n ∈ ℕ) → ℕ: n + n\n\n'
      'theorem d(n ∈ ℕ): double(n) = n + n\n',
    );
    File(p.join(b.path, 'B.prooflang'))
        .writeAsStringSync('module B\n\ntheorem e(n ∈ ℕ): n = n\n');
    final (code, out, err) = await run([
      'find',
      'double(_) = _',
      a.path,
      b.path,
      '--format',
      'json',
    ]);
    expect(code, 0, reason: err);
    expect(out, contains('"declaration": "A.d"'));
  });

  test('the text format lists each match and how to cite it', () async {
    final (code, out, err) = await run(['find', '_ ∣ _ * _', fixture]);
    expect(code, 0, reason: err);
    expect(out, contains('unbuilt  M.dvd_mul ($fixture/M.prooflang:6)'));
    expect(out, contains('  a: ℕ, b: ℕ ⊢ a ∣ a * b'));
    expect(out, contains('  matched in hypothesis h'));
    expect(out, contains('  cite: strategy simplify(using = [M.dvd_mul])'));
    expect(out, endsWith('2 theorems match _ ∣ _ * _.\n'));
  });

  test('a found theorem is citable by submit', () async {
    File(p.join(tmp.path, 'M.prooflang')).writeAsStringSync(
      'module M\n\ntheorem dvd_mul(a, b ∈ ℕ): a ∣ a * b\n\n'
      'proof dvd_mul: strategy automatic\n',
    );
    File(p.join(tmp.path, 'N.prooflang')).writeAsStringSync(
      'module N\n\nimport M\n\ntheorem again(x, y ∈ ℕ): x ∣ x * y\n',
    );
    final m = await found('_ ∣ _ * _', tmp.path);
    final cite = m['M.dvd_mul']!['cite'] as Map<String, Object?>;
    final (code, out, err) = await run([
      'submit',
      'N.again',
      '--strategy',
      cite['strategy'] as String,
      '--native',
      tmp.path,
    ]);
    expect(code, 0, reason: '$out$err');
    expect(out, contains('✓ verified  N.again'));
  });

  test('the citation is qualified: two modules may share a name', () async {
    for (final name in ['A', 'B']) {
      File(p.join(tmp.path, '$name.prooflang')).writeAsStringSync(
        'module $name\n\ntheorem dvd_mul(a, b ∈ ℕ): a ∣ a * b\n\n'
        'proof dvd_mul: strategy automatic\n',
      );
    }
    File(p.join(tmp.path, 'C.prooflang')).writeAsStringSync(
      'module C\n\nimport A\nimport B\n\n'
      'theorem again(x, y ∈ ℕ): x ∣ x * y\n',
    );
    final m = await found('_ ∣ _ * _', tmp.path);
    final cite = (m['A.dvd_mul']!['cite'] as Map)['strategy'] as String;
    expect(cite, 'simplify(using = [A.dvd_mul])');
    final (code, out, err) = await run([
      'submit',
      'C.again',
      '--strategy',
      cite,
      '--native',
      tmp.path,
    ]);
    expect(code, 0, reason: '$out$err');
  });

  test('a pattern that does not elaborate says why', () async {
    final (code, _, err) = await run(['find', 'nope(_)', fixture]);
    expect(code, 1);
    expect(err, contains("unknown name 'nope'"));
    expect(err, contains('the pattern does not elaborate'));
  });

  test('`_` stays a name where it is one', () async {
    // In a project's own theorem, `_` is no hole: an unknown name.
    File(p.join(tmp.path, 'U.prooflang'))
        .writeAsStringSync('module U\n\ntheorem t(a ∈ ℕ): a = _\n');
    final (code, out, _) = await run(['check', tmp.path]);
    expect(code, 1);
    expect(out, contains("unknown name '_'"));
  });

  test('--lean takes no project paths', () async {
    final (code, _, err) = await run([
      'find',
      '_ ≤ _',
      fixture,
      '--lean',
      'Mathlib.Order.Basic',
    ]);
    expect(code, 64);
    expect(err, contains('give no project paths'));
  });

  test('the JSON format is pinned by a golden', () async {
    // Regenerate with UPDATE_GOLDENS=1, deliberately: agents read it.
    final (code, out, err) = await run([
      'find',
      '_ ∣ _ * _',
      fixture,
      '--format',
      'json',
    ]);
    expect(code, 0, reason: err);
    final golden = File('test/golden/cli/find.json');
    if (Platform.environment['UPDATE_GOLDENS'] == '1') {
      golden
        ..parent.createSync(recursive: true)
        ..writeAsStringSync(out);
    }
    expect(out, golden.readAsStringSync());
  });
}
