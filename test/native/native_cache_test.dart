// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

// Each test runs two or three native builds (about 20 s alone): the default
// 30 s timeout failed one under a full parallel run's load.
@Timeout(Duration(minutes: 5))
library;

import 'dart:convert';
import 'dart:io';

import 'package:path/path.dart' as p;
import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/kernel/kernel_certificate.dart';
import 'package:prooflang/src/kernel/kernel_expr.dart';
import 'package:prooflang/src/kernel/kernel_level.dart';
import 'package:prooflang/src/kernel/kernel_name.dart';
import 'package:prooflang/src/kernel/kernel_writer.dart';
import 'package:test/test.dart';

/// The native proof cache (since 0.47.0): `build --native` reuses an
/// earlier build's proofs, each checked by the kernel again, and its
/// verdicts on what needs Lean; a stale or tampered entry is proved again.
void main() {
  late Directory tmp;
  setUp(() => tmp = Directory.systemTemp.createTempSync('prooflang_nc_'));
  tearDown(() => tmp.deleteSync(recursive: true));

  const source = '''
module M

theorem plus(a, b ∈ ℕ, h: a ≤ b): a + 1 ≤ b + 1
proof plus:
    strategy automatic

theorem open_one(a ∈ ℕ): a * a = a
proof open_one:
    strategy automatic
''';

  /// Builds the project with [text] in [file] natively; its output.
  Future<String> build(
    String text, {
    bool explain = false,
    bool cache = true,
    String file = 'M.prooflang',
  }) async {
    File(p.join(tmp.path, file)).writeAsStringSync(text);
    final out = StringBuffer(), err = StringBuffer();
    await runCli(
      [
        'build',
        tmp.path,
        '--native',
        if (explain) '--explain',
        if (!cache) '--no-cache',
      ],
      out: out,
      err: err,
    );
    return '$out$err';
  }

  File cacheFile() =>
      File(p.join(tmp.path, 'generated', 'native-cache', 'proofs.json'));

  test('a second build answers from the cache, the same verdicts', () async {
    final first = await build(source);
    expect(first, contains('Native: 1 proved without Lean, 1 need Lean ('));
    expect(cacheFile().existsSync(), isTrue);
    final second = await build(source);
    expect(
      second,
      contains('Native: 1 proved without Lean, 1 need Lean, 2 from the cache'),
    );
    expect(second, contains('✓ verified  M.plus'));
  });

  test('--no-cache neither reads nor writes it', () async {
    await build(source, cache: false);
    expect(cacheFile().existsSync(), isFalse);
  });

  test('a tampered proof is rejected by the kernel and proved again', () async {
    await build(source);
    // Every cached proof replaced by `True.intro`: a term, but no proof of
    // `a + 1 ≤ b + 1`.
    final json = jsonDecode(cacheFile().readAsStringSync()) as Map;
    final entries = (json['entries'] as Map).cast<String, Object?>();
    final bogus = writeTerm(Const(KName.parse('True.intro'), const []));
    for (final k in entries.keys) {
      if ((entries[k] as Map).containsKey('proof')) {
        entries[k] = {'proof': bogus};
      }
    }
    cacheFile().writeAsStringSync(jsonEncode(json));
    final out = await build(source);
    // Proved again, not from the cache (only the failure's verdict was).
    expect(
      out,
      contains('Native: 1 proved without Lean, 1 need Lean, 1 from the cache'),
    );
    expect(out, contains('✓ verified  M.plus'));
  });

  test('a damaged entry is a missing one, not a crash', () async {
    await build(source);
    final json = jsonDecode(cacheFile().readAsStringSync()) as Map;
    final entries = (json['entries'] as Map).cast<String, Object?>();
    for (final k in entries.keys) {
      entries[k] = {
        'proof': ['PLTERM 1', 3],
      };
    }
    cacheFile().writeAsStringSync(jsonEncode(json));
    final out = await build(source);
    expect(out, contains('Native: 1 proved without Lean, 1 need Lean ('));
  });

  test('a failure is tried again once another module changes', () async {
    // `B.later` needs Lean; editing `A` (which it imports) may change that,
    // so its verdict is not reused, while `B.now`'s proof is (the kernel
    // checks it again).
    File(p.join(tmp.path, 'A.prooflang')).writeAsStringSync('''
module A

theorem first(a ∈ ℕ): a ≤ a + 1
proof first:
    strategy automatic
''');
    const b = '''
module B

import A

theorem now(a ∈ ℕ): a + 0 = a
proof now:
    strategy automatic

theorem later(a ∈ ℕ): a * a = a
proof later:
    strategy automatic
''';
    await build(b, file: 'B.prooflang');
    final again = await build(b, file: 'B.prooflang');
    expect(again, contains('3 from the cache'));
    File(p.join(tmp.path, 'A.prooflang')).writeAsStringSync('''
module A

theorem first(a ∈ ℕ): a ≤ a + 1
proof first:
    strategy automatic

theorem second(a ∈ ℕ): a ≤ a + 2
proof second:
    strategy automatic
''');
    final edited = await build(b, file: 'B.prooflang');
    // `A`'s both proved afresh, `B.later` tried again: `B.now` alone.
    expect(edited, contains('1 from the cache'));
  });

  test('an edited module misses: its entries are proved again', () async {
    await build(source);
    final edited = source.replaceFirst('a + 1 ≤ b + 1', 'a + 2 ≤ b + 2');
    final out = await build(edited);
    expect(out, contains('Native: 1 proved without Lean, 1 need Lean ('));
    expect(out, isNot(contains('from the cache')));
  });

  test('--explain proves the failures again, and names the slowest', () async {
    await build(source);
    final out = await build(source, explain: true);
    // The proof from the cache, the failure tried again for its reasons.
    expect(out, contains('1 from the cache'));
    expect(out, contains('explain M.open_one'));
    expect(out, contains(RegExp(r'time M\.(plus|open_one) — \d+ ms')));
  });

  group('PLTERM terms', () {
    test('a term round-trips', () {
      final nat = Const(KName.parse('Nat'), const []);
      final term = Lam(
        KName.parse('x'),
        nat,
        App(Const(KName.parse('Nat.succ'), const []), BVar(0)),
        BinderInfo.implicit,
      );
      final back = readTerm(writeTerm(term));
      expect(back, term);
      expect((back as Lam).info, BinderInfo.implicit);
      expect(
        readTerm(writeTerm(Sort(Level.zero.succ()))),
        Sort(Level.zero.succ()),
      );
    });

    test('malformed or foreign records are refused', () {
      expect(() => readTerm(['PLCERT 1']), throwsA(isA<CertificateError>()));
      expect(
        () => readTerm(['PLTERM 1', 'D AX 1 0 0']),
        throwsA(isA<CertificateError>()),
      );
      expect(
        () => readTerm(['PLTERM 1', 'T 7']),
        throwsA(isA<CertificateError>()),
      );
    });
  });
}
