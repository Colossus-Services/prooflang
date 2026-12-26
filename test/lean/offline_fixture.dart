// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

/// The shared setup of the offline-verification tests: `build --certify`
/// (with Lean) then `verify --offline` (ProofLang's own kernel, no Lean).
///
/// The tests are split across files (`offline_verify_*_test.dart`) so that
/// they run in parallel: each offline verification of a certificate with
/// Mathlib's reals re-checks ~7000 declarations (≈3 s since 0.10.0; ≈30 s
/// before the kernel's failure cache), and one file would serialise them.
library;

import 'dart:convert';
import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/lean/certificate_export.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:test/test.dart';

/// The project the tests certify: an axiom, a recursive definition, an
/// inductive type, a theorem about ℝ (so the certificate reaches into
/// Mathlib), an open theorem, and one proved by a stored search script.
const offlineSource = '''
module Off

axiom choice_free: ∀ n ∈ ℕ: n = n

definition sum_to(n ∈ ℕ) → ℕ:
    match n:
        0 ↦ 0
        k + 1 ↦ sum_to(k) + (k + 1)

inductive Tree(α: Type):
    leaf
    node(left: Tree(α), value ∈ α, right: Tree(α))

definition size(t: Tree(α)) → ℕ:
    match t:
        leaf ↦ 0
        node(l, v, r) ↦ size(l) + 1 + size(r)

theorem gauss(n ∈ ℕ): 2 * sum_to(n) = n * (n + 1)
proof gauss: strategy induction(on = n)

theorem size_leaf: size((leaf : Tree(ℕ))) = 0
proof size_leaf: by: rfl

theorem uses_axiom(m ∈ ℕ): m = m
proof uses_axiom: by: exact choice_free m

theorem squares(a, b ∈ ℝ): (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2
proof squares: strategy automatic

theorem open_one(n ∈ ℕ): n ≤ n * n + 1

theorem searched(n ∈ ℕ): n + 0 = n
proof searched: strategy search(depth = 2, timeout = 20s)
''';

/// [offlineSource] without its theorem about ℝ: a certificate of `Init`
/// alone, which checks in well under a second. Only the tests about
/// library linking need the ℝ one; the rejection tests use this.
final offlineInitOnly = offlineSource.replaceFirst(
  'theorem squares(a, b ∈ ℝ): (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2\n'
      'proof squares: strategy automatic\n',
  '',
);

/// The Mathlib to build with, the CLI helpers, and the per-group certified
/// project ([certifiedProject]) that each test gets a copy of in [tmp].
final class OfflineFixture {
  /// The Mathlib packages to build with; null with [skip].
  final String? packages;

  /// Why the tests are skipped (no Mathlib v4.36.0), or null.
  final String? skip;

  OfflineFixture._(this.packages, this.skip);

  factory OfflineFixture() {
    try {
      return OfflineFixture._(hostMathlibLocator().locate().packagesDir, null);
    } on LeanSetupError catch (e) {
      return OfflineFixture._(
        null,
        'no Mathlib v4.36.0 available: ${e.message.split('\n').first}',
      );
    }
  }

  /// This test's copy of the group's certified project.
  late Directory tmp;

  /// Runs the CLI with [args] (with the Mathlib packages, unless it is an
  /// offline verification): its exit code and output.
  Future<(int, String)> run(List<String> args) async {
    final out = StringBuffer();
    final code = await runCli(
      [
        ...args,
        if (args.first != 'verify' || !args.contains('--offline')) ...[
          '--lean-packages',
          packages!,
        ],
      ],
      out: out,
      err: out,
    );
    return (code, '$out');
  }

  /// `verify --offline` (with [trust], `--trust-elaboration`) of [dir]:
  /// each obligation's JSON record, by the theorem's short name.
  Future<Map<String, Map<String, Object?>>> offlineRecords(
    String dir, {
    bool trust = false,
  }) async {
    final out = StringBuffer();
    await runCli(
      [
        'verify',
        dir,
        '--offline',
        if (trust) '--trust-elaboration',
        '--format',
        'json',
      ],
      out: out,
      err: StringBuffer(),
    );
    final json = jsonDecode(out.toString()) as Map;
    return {
      for (final r in (json['records'] as List).cast<Map<String, Object?>>())
        (r['declaration'] as String).split('.').last: r,
    };
  }

  /// Replaces this test's certified source, of one obligation, by [source],
  /// and makes the manifest accept it, as a forger would: the offline record
  /// of its theorem [name], which only the certificate's own statement then
  /// tells from the certified one.
  Future<Map<String, Object?>> restated(String source, String name) async {
    final file = File('${tmp.path}/Off.prooflang')..writeAsStringSync(source);
    final lean = StringBuffer();
    final errors = StringBuffer();
    expect(
      await runCli(['compile', file.path], out: lean, err: errors),
      0,
      reason: '$errors',
    );
    final before = (await offlineRecords(tmp.path))[name]!;
    final manifestFile = File(
      '${tmp.path}/generated/certificate/manifest.json',
    );
    final manifest = jsonDecode(manifestFile.readAsStringSync()) as Map;
    (manifest['modules'] as Map).updateAll(
      (_, _) => moduleTextHash(lean.toString()),
    );
    (manifest['obligations'] as Map).updateAll((_, _) => before['obligation']);
    manifestFile.writeAsStringSync(jsonEncode(manifest));
    return (await offlineRecords(tmp.path))[name]!;
  }

  /// Sets up, in the enclosing group, one certified build of [src] (with
  /// Lean, done once; [certified] obligations) and, for each test, a fresh
  /// copy of it in [tmp]: several tests tamper with their copy.
  void certifiedProject(String src, int certified) {
    late Directory template;
    setUpAll(() async {
      template = Directory.systemTemp.createTempSync('prooflang_offline_');
      File('${template.path}/Off.prooflang').writeAsStringSync(src);
      final (code, out) = await run(['build', template.path, '--certify']);
      expect(code, 0, reason: out);
      expect(out, contains('Certificate: $certified obligation(s)'));
    });
    tearDownAll(() => template.deleteSync(recursive: true));
    setUp(() {
      tmp = Directory.systemTemp.createTempSync('prooflang_offline_');
      _copyProject(template, tmp);
    });
    tearDown(() => tmp.deleteSync(recursive: true));
  }
}

/// Copies the certified project [from] into [to]: sources, the generated
/// Lean (with its search store) and the certificate. Lake's build
/// directories (`.lake`) are left out: the tests only verify offline or
/// regenerate text, and never run Lean on the copy. Used by
/// [OfflineFixture.certifiedProject] before each test.
void _copyProject(Directory from, Directory to) {
  for (final e in from.listSync(recursive: true, followLinks: false)) {
    final rel = e.path.substring(from.path.length + 1);
    if (rel.split(Platform.pathSeparator).contains('.lake')) continue;
    final target = '${to.path}${Platform.pathSeparator}$rel';
    if (e is Directory) {
      Directory(target).createSync(recursive: true);
    } else if (e is File) {
      File(target).parent.createSync(recursive: true);
      e.copySync(target);
    }
  }
}
