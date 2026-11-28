// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:convert';
import 'dart:io';

import 'package:path/path.dart' as p;
import 'package:prooflang/src/cli/cli.dart';
import 'package:test/test.dart';

/// `build --native` end to end, through the CLI (no Lean needed).
void main() {
  late Directory tmp;
  setUp(() => tmp = Directory.systemTemp.createTempSync('prooflang_nb_'));
  tearDown(() => tmp.deleteSync(recursive: true));

  /// Builds a one-module project of [source] natively; (stdout, stderr).
  Future<(String, String)> build(String source, {bool json = false}) async {
    File(p.join(tmp.path, 'M.prooflang')).writeAsStringSync(source);
    final out = StringBuffer(), err = StringBuffer();
    await runCli(
      [
        'build',
        tmp.path,
        '--native',
        if (json) ...['--format', 'json'],
      ],
      out: out,
      err: err,
    );
    return ('$out', '$err');
  }

  /// The `unproved` reasons of the native manifest.
  Map<String, Object?> unproved() {
    final manifest = File(
      p.join(tmp.path, 'generated', 'certificate-native', 'manifest.json'),
    );
    final j = jsonDecode(manifest.readAsStringSync()) as Map<String, Object?>;
    return (j['unproved'] as Map<String, Object?>?) ?? const {};
  }

  test('never replaces the Lean-made certificate', () async {
    // What `build --certify` wrote stands for a Lean-made certificate.
    final lean = Directory(p.join(tmp.path, 'generated', 'certificate'))
      ..createSync(recursive: true);
    final marker = File(p.join(lean.path, 'manifest.json'))
      ..writeAsStringSync('{"lean": true}');
    await build(
      'module M\n\ntheorem t: 2 + 2 = 4\nproof t: strategy automatic\n',
    );
    expect(marker.readAsStringSync(), '{"lean": true}');
    expect(
      File(
        p.join(
          tmp.path,
          'generated',
          'certificate-native',
          'certificate.plcert',
        ),
      ).existsSync(),
      isTrue,
    );
  });

  test('--format json keeps stdout a single JSON document', () async {
    final (out, err) = await build(
      'module M\n\ntheorem t: 2 + 2 = 4\nproof t: strategy automatic\n',
      json: true,
    );
    final doc = jsonDecode(out) as Map<String, Object?>;
    expect(doc['records'], hasLength(1));
    expect(err, contains('Native: 1 proved without Lean'));
  });

  test('an order at Prop is outside the fragment, not a bad proof', () async {
    // `≤` is elaborated at ℕ only: at a `Prop` it is ill-typed, which is
    // a gap in the fragment, not a bad proof.
    await build(
      'module M\n\ntheorem t(p ∈ Prop): p ≤ p\nproof t: strategy automatic\n',
    );
    final reasons = unproved().values.join('\n');
    expect(reasons, contains('outside the native fragment'));
    expect(reasons, isNot(contains('rejected by the kernel')));
  });

  test('a constructor of a type not compiled says why', () async {
    // Mutual types are outside the fragment: the statement meets the
    // constructor `ezero` first, and still gets the type's reason.
    await build('''
module M

mutual inductive Even:
    ezero
    esucc(o: Odd)

mutual inductive Odd:
    osucc(e: Even)

theorem t: ezero = ezero
proof t: strategy automatic
''');
    final reasons = unproved().values.join('\n');
    expect(reasons, contains('Even.ezero'));
    expect(reasons, contains('mutual inductive types'));
  });

  test('an equation is elaborated at its inferred type', () async {
    // `=` takes its carrier from the kernel: here `Prop`, proved by rfl.
    final (_, err) = await build(
      'module M\n\ntheorem t(p ∈ Prop): p = p\nproof t: strategy automatic\n',
      json: true,
    );
    expect(err, contains('Native: 1 proved without Lean'));
  });

  test('says why a definition it depends on did not compile', () async {
    await build('''
module M

definition f(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        1 ↦ 1
        k + 2 ↦ f(k)

theorem t(n ∈ ℕ): f(n) = f(n)
proof t: strategy automatic
''');
    final reasons = unproved().values.join('\n');
    expect(reasons, contains('which is not compiled natively: '));
  });
}
