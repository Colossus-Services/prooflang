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

/// `prooflang obligations` and `prooflang submit` (since 0.51.0), without
/// Lean (`--native`); `test/lean/submit_lean_test.dart` checks a `by:`
/// candidate with Lean.
void main() {
  late Directory tmp;
  setUp(() => tmp = Directory.systemTemp.createTempSync('prooflang_agent_'));
  tearDown(() => tmp.deleteSync(recursive: true));

  const source = '''
module M

theorem easy(n ∈ ℕ): n + 0 = n

proof easy: strategy automatic

theorem open_one(a, b ∈ ℕ, h: a ≤ b): a < b + 1

theorem hard(n ∈ ℕ): n * n > n
''';

  File module() => File(p.join(tmp.path, 'M.prooflang'));

  Future<(int, String, String)> run(List<String> args) async {
    final out = StringBuffer(), err = StringBuffer();
    final code = await runCli(args, out: out, err: err);
    return (code, '$out', '$err');
  }

  /// `obligations --format json` on the project: declaration → its entry.
  Future<Map<String, Map<String, Object?>>> listed({bool all = false}) async {
    final (code, out, err) = await run([
      'obligations',
      tmp.path,
      '--format',
      'json',
      if (all) '--all',
    ]);
    expect(code, 0, reason: err);
    final json = jsonDecode(out) as Map<String, Object?>;
    return {
      for (final o
          in (json['obligations'] as List).cast<Map<String, Object?>>())
        o['declaration'] as String: o,
    };
  }

  test('before a build every obligation is listed, unbuilt', () async {
    module().writeAsStringSync(source);
    final o = await listed();
    expect(o.keys, {'M.easy', 'M.open_one', 'M.hard'});
    expect(o['M.open_one']!['lastBuild'], {'status': 'unbuilt'});
    // What an agent needs: the goal, the context, the span, the id.
    final open = o['M.open_one']!;
    expect((open['goal'] as Map)['pretty'], 'a < b + 1');
    expect(
      [for (final e in (open['context'] as List).cast<Map>()) e['name']],
      ['a', 'b', 'h'],
    );
    expect((open['span'] as Map)['start'], containsPair('line', 7));
    expect(open['id'], startsWith('pl1:'));
  });

  test('after a build, only what it did not verify, with why', () async {
    module().writeAsStringSync(source);
    await run(['build', tmp.path, '--native']);
    final o = await listed();
    expect(o.keys, {'M.open_one', 'M.hard'});
    expect(
      (o['M.open_one']!['lastBuild'] as Map)['reason'],
      contains('no proof given'),
    );
    final everything = await listed(all: true);
    expect(
      everything['M.easy']!['lastBuild'],
      containsPair('status', 'verified'),
    );
  });

  test(
    'a submitted strategy is checked, and applied only on request',
    () async {
      module().writeAsStringSync(source);
      final (code, out, _) = await run([
        'submit',
        'M.open_one',
        tmp.path,
        '--native',
        '--strategy',
        'automatic',
      ]);
      expect(code, 0, reason: out);
      expect(out, contains('✓ verified  M.open_one'));
      expect(module().readAsStringSync(), source, reason: 'not applied');

      // By id, applied: the source gets the proof, and a build verifies it.
      final id = (await listed())['M.open_one']!['id'] as String;
      final (applied, json, _) = await run([
        'submit',
        id,
        tmp.path,
        '--native',
        '--strategy',
        'automatic',
        '--apply',
        '--format',
        'json',
      ]);
      expect(applied, 0);
      expect(jsonDecode(json), containsPair('applied', true));
      expect(
        module().readAsStringSync(),
        contains(
          'theorem open_one(a, b ∈ ℕ, h: a ≤ b): a < b + 1\n\n'
          'proof open_one: strategy automatic\n\ntheorem hard',
        ),
      );
      await run(['build', tmp.path, '--native']);
      expect((await listed()).keys, {'M.hard'});
    },
  );

  test(
    'a candidate that does not prove it is refused, nothing written',
    () async {
      // `hard` is false (n = 1): no candidate proves it.
      module().writeAsStringSync(source);
      final (code, json, _) = await run([
        'submit',
        'M.hard',
        tmp.path,
        '--native',
        '--strategy',
        'simplify(using = [])',
        '--apply',
        '--format',
        'json',
      ]);
      expect(code, isNot(0));
      final r = jsonDecode(json) as Map<String, Object?>;
      expect(r['status'], isNot('verified'));
      expect(r['applied'], false);
      expect(r['reason'], isNotNull);
      expect(module().readAsStringSync(), source);
    },
  );

  test('a by: block checked natively is never applied', () async {
    // Natively the prover may complete a block the tactics do not run.
    module().writeAsStringSync(source);
    final (code, _, err) = await run([
      'submit',
      'M.open_one',
      tmp.path,
      '--native',
      '--by',
      'omega',
      '--apply',
    ]);
    expect(code, isNot(0));
    expect(err, contains('--apply with --native takes a --strategy only'));
    expect(module().readAsStringSync(), source);
  });

  test('the JSON format is pinned by a golden', () async {
    // Regenerate with UPDATE_GOLDENS=1, deliberately: agents read it.
    const fixture = 'test/fixtures/obligations';
    final (code, out, err) = await run([
      'obligations',
      fixture,
      '--format',
      'json',
    ]);
    expect(code, 0, reason: err);
    final golden = File('test/golden/cli/obligations.json');
    if (Platform.environment['UPDATE_GOLDENS'] == '1') {
      golden
        ..parent.createSync(recursive: true)
        ..writeAsStringSync(out);
    }
    expect(out, golden.readAsStringSync());
  });

  test('an unknown obligation says how to name one', () async {
    module().writeAsStringSync(source);
    final (code, _, err) = await run([
      'submit',
      'M.nothing',
      tmp.path,
      '--native',
      '--strategy',
      'automatic',
    ]);
    expect(code, isNot(0));
    expect(err, contains('prooflang obligations'));
  });
}
