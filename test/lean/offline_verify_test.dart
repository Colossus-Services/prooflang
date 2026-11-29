// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@Tags(['lean'])
library;

import 'dart:convert';
import 'dart:io';

import 'package:prooflang/prooflang.dart';
import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:prooflang/src/lean/lean_build.dart';
import 'package:prooflang/src/lean/lean_project.dart';
import 'package:prooflang/src/verify/offline_verify.dart';
import 'package:test/test.dart';

/// `build --certify` (with Lean) then `verify --offline` (ProofLang's own
/// kernel, no Lean): what offline verification accepts, and what it
/// refuses — a stale source, a tampered certificate, a missing one.
void main() {
  String? packages;
  String? skip;
  try {
    packages = hostMathlibLocator().locate().packagesDir;
  } on LeanSetupError catch (e) {
    skip = 'no Mathlib v4.36.0 available: ${e.message.split('\n').first}';
  }

  const source = '''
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
    final text = out.toString();
    final json =
        jsonDecode(text.substring(text.lastIndexOf('{\n  "version"'))) as Map;
    return {
      for (final r in (json['records'] as List).cast<Map<String, Object?>>())
        (r['declaration'] as String).split('.').last: r,
    };
  }

  // [source] without its theorem about ℝ: a certificate of `Init` alone.
  // Checking the ℝ one re-checks ~7000 Mathlib declarations (≈30 s per
  // offline verification), which only the tests about library linking
  // need; the rejection tests use this one.
  final initOnly = source.replaceFirst(
    'theorem squares(a, b ∈ ℝ): (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2\n'
        'proof squares: strategy automatic\n',
    '',
  );

  late Directory tmp;

  /// Sets up, in the enclosing group, one certified build of [src] (with
  /// Lean, done once) and, for each test, a fresh copy of it in [tmp]:
  /// several tests tamper with their copy.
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

  group('offline verification, with the library', skip: skip, () {
    certifiedProject(source, 5);

    test(
      'fully linked proofs verify without Lean; the rest need trust',
      () async {
        final r = await offlineRecords(tmp.path);
        // Statement, library (pinned) and axiom all linked by hash.
        for (final t in ['uses_axiom', 'squares']) {
          expect(r[t]!['status'], 'verified', reason: '$t: ${r[t]}');
          expect(r[t]!['checker'], 'prooflangKernel');
          expect(r[t]!['link'], 'hash', reason: t);
        }
        // A declared ProofLang axiom is allowed (it states the ProofLang
        // axiom), and reported.
        expect(r['uses_axiom']!['axioms'], contains('Off.choice_free'));
        // A recursive definition and an inductive type do not convert back:
        // their meaning is Lean's elaboration, so strict mode refuses.
        for (final t in ['gauss', 'size_leaf']) {
          expect(r[t]!['status'], 'failed', reason: t);
          expect(r[t]!['reason'], contains('not fully linked'), reason: t);
        }
        // An open theorem was never certified: it is not verified offline.
        expect(r['open_one']!['status'], 'failed');
        expect(r['open_one']!['reason'], contains('not in the certificate'));

        // Trusting Lean's elaboration accepts them, and says so.
        final trusted = await offlineRecords(tmp.path, trust: true);
        for (final t in ['gauss', 'size_leaf']) {
          expect(trusted[t]!['status'], 'verified', reason: t);
          expect(trusted[t]!['link'], 'source', reason: t);
        }
        expect(trusted['squares']!['link'], 'hash');
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test(
      'a library declaration that is not Mathlib\'s fails its theorem',
      () async {
        // Offline verification with pins that disagree with the certificate's
        // `Real` (as if the certificate had redefined it).
        final c = Compilation.run(
          MemorySourceProvider({'${tmp.path}/Off.prooflang': source}),
          root: tmp.path,
          config: null,
          entryPaths: ['${tmp.path}/Off.prooflang'],
        );
        final certDir = '${tmp.path}/generated/certificate';
        final generated = await buildLean(
          modules: c.elaboration.modules,
          sources: {for (final m in c.graph.modules) m.name: m.parsed.file},
          typeOf: (r) => c.environment[r]?.type,
          structureOf: c.environment.structure,
          externOf: c.environment.extern,
          options: LeanBuildOptions(
            outputDir: '${tmp.path}/scratch',
            runLean: false,
            searchScriptsFrom: '$certDir/search.json',
          ),
        );
        final pins = {...loadLibraryPins()!, 'Real': '0' * 32};
        final v = verifyOffline(
          modules: c.elaboration.modules,
          outputs: [
            for (final o in generated.outputs)
              if (o.proofLangModule.isNotEmpty) o,
          ],
          typeOf: (r) => c.environment[r]?.type,
          identity: c.environment.identity,
          dir: certDir,
          libraryPins: pins,
        );
        final squares = v.records.singleWhere(
          (r) => r.declaration.endsWith('.squares'),
        );
        expect(squares.status, VerificationStatus.failed);
        expect(squares.reason, contains("Real is not Mathlib's"));
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );
  });

  group('offline verification refuses', skip: skip, () {
    certifiedProject(initOnly, 4);

    test(
      'a certificate whose project axiom states something else fails',
      () async {
        // Restate `Off.choice_free : ∀ n, n = n` as `∀ n, (λ x, x = x) n`:
        // definitionally equal (the kernel accepts it, and `uses_axiom`'s
        // proof still checks), but not the ProofLang axiom's statement.
        final cert = File(
          '${tmp.path}/generated/certificate/certificate.plcert',
        );
        final lines = cert.readAsLinesSync();
        String? axName;
        for (final l in lines.where((l) => l.startsWith('N '))) {
          if (l.endsWith('"choice_free"')) axName = l.split(' ')[1];
        }
        final ax = lines.indexWhere(
          (l) => l.startsWith('D AX ') && l.split(' ')[2] == axName,
        );
        final axParts = lines[ax].split(' ');
        // `E <type> f d <name> <domain> <body>`
        final pi = lines
            .firstWhere((l) => l.startsWith('E ${axParts[3]} f '))
            .split(' ');
        final v0 = lines
            .firstWhere((l) => RegExp(r'^E \d+ v 0$').hasMatch(l))
            .split(' ')[1];
        final next =
            1 +
            lines
                .where((l) => l.startsWith('E '))
                .map((l) => int.parse(l.split(' ')[1]))
                .reduce((a, b) => a > b ? a : b);
        final (lam, app, newPi) = (next, next + 1, next + 2);
        axParts[3] = '$newPi';
        lines
          ..[ax] = axParts.join(' ')
          ..insertAll(ax, [
            'E $lam l d ${pi[4]} ${pi[5]} ${pi[6]}',
            'E $app a $lam $v0',
            'E $newPi f d ${pi[4]} ${pi[5]} $app',
          ]);
        cert.writeAsStringSync('${lines.join('\n')}\n');
        final r = await offlineRecords(tmp.path);
        expect(r['uses_axiom']!['status'], 'failed');
        expect(
          r['uses_axiom']!['reason'],
          contains('does not state the ProofLang axiom'),
        );
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );

    test('the certificate carries its search scripts', () async {
      // A machine with no local search store (a fresh checkout) regenerates
      // the same Lean from the scripts shipped in the certificate.
      final store = File('${tmp.path}/generated/lean/.prooflang-search.json');
      expect(store.existsSync(), isTrue);
      expect(
        File('${tmp.path}/generated/certificate/search.json').existsSync(),
        isTrue,
      );
      store.deleteSync();
      final r = await offlineRecords(tmp.path);
      expect(r['searched']!['status'], 'verified', reason: '${r['searched']}');
      expect(r['searched']!['link'], 'hash');
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('a source edited after certifying is not verified by it', () async {
      File('${tmp.path}/Off.prooflang').writeAsStringSync(
        initOnly.replaceFirst(
          'theorem size_leaf: size((leaf : Tree(ℕ))) = 0',
          'theorem size_leaf: size((leaf : Tree(ℕ))) = 0 + 0',
        ),
      );
      final r = await offlineRecords(tmp.path);
      expect(r['size_leaf']!['status'], 'failed');
      expect(r['size_leaf']!['reason'], contains('another version'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test('a tampered certificate verifies nothing', () async {
      final cert = File('${tmp.path}/generated/certificate/certificate.plcert');
      final lines = cert.readAsLinesSync();
      // Give the last theorem the proof of the first one.
      final thms = [
        for (var i = 0; i < lines.length; i++)
          if (lines[i].startsWith('D THM ')) i,
      ];
      final last = lines[thms.last].split(' ');
      last[4] = lines[thms.first].split(' ')[4];
      lines[thms.last] = last.join(' ');
      cert.writeAsStringSync('${lines.join('\n')}\n');
      final (code, out) = await run(['verify', tmp.path, '--offline']);
      expect(code, 1);
      expect(out, contains('rejected the certificate'));
      expect(out, contains('0 verified'));
    }, timeout: const Timeout(Duration(minutes: 10)));

    test(
      'without a certificate, offline verification says how to get one',
      () async {
        Directory('${tmp.path}/generated/certificate')
            .deleteSync(recursive: true);
        final (code, out) = await run(['verify', tmp.path, '--offline']);
        expect(code, 1);
        expect(out, contains('prooflang build --certify'));
      },
      timeout: const Timeout(Duration(minutes: 10)),
    );
  });
}

/// Copies the certified project [from] into [to]: sources, the generated
/// Lean (with its search store) and the certificate. Lake's build
/// directories (`.lake`) are left out: the tests only verify offline or
/// regenerate text, and never run Lean on the copy. Used by each test's
/// `setUp`, so tests can tamper with their copy of the one build.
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
