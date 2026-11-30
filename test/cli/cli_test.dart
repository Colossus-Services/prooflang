// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:convert';
import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/version.dart';
import 'package:test/test.dart';

Future<(int, String, String)> run(List<String> args) async {
  final out = StringBuffer();
  final err = StringBuffer();
  final code = await runCli(args, out: out, err: err);
  return (code, out.toString(), err.toString());
}

void main() {
  late Directory tmp;
  setUp(() => tmp = Directory.systemTemp.createTempSync('prooflang_cli_'));
  tearDown(() => tmp.deleteSync(recursive: true));

  File write(String name, String text) =>
      File('${tmp.path}/$name')..writeAsStringSync(text);

  test('--version', () async {
    final (code, out, _) = await run(['--version']);
    expect(code, 0);
    expect(out.trim(), 'prooflang $prooflangVersion');
  });

  // Lean-free parts of the Phase 3 commands; running Lean is covered by the
  // `lean`-tagged test/lean/build_lean_test.dart.
  group('Lean commands without running Lean', () {
    const positiveProduct = 'example/benchmark/05_positive_product.prooflang';

    test('compile --target lean prints the generated module', () async {
      final (code, out, _) = await run([
        'compile',
        positiveProduct,
        '--target',
        'lean',
      ]);
      expect(code, 0);
      expect(out, contains('namespace Benchmark.PositiveProduct'));
      expect(out, contains('theorem positive_product (a : ℝ) (b : ℝ)'));
      expect(out, contains('#print axioms Benchmark.PositiveProduct.'));
    });

    test('import-lean takes either --decl or --all, not both', () async {
      for (final args in [
        ['import-lean', 'Mathlib.Data.Nat.Dist'],
        ['import-lean', 'Mathlib.Data.Nat.Dist', '--all', '--decl', 'Nat.dist'],
      ]) {
        final (code, _, err) = await run(args);
        expect(code, 64, reason: args.join(' '));
        expect(err, contains('Give either --decl (one or more) or --all.'));
      }
    });

    test('export-lean writes a Lake project without running Lean', () async {
      write('T.prooflang', 'module T\ntheorem t: 1 = 1\nproof t: by: rfl\n');
      final (code, out, _) = await run(['export-lean', tmp.path]);
      expect(code, 0, reason: out);
      final dir = '${tmp.path}/generated/lean';
      expect(
        File('$dir/lean-toolchain').readAsStringSync(),
        'leanprover/lean4:v4.36.0\n',
      );
      expect(
        File('$dir/lakefile.toml').readAsStringSync(),
        contains('rev = "v4.36.0"'),
      );
      expect(File('$dir/ProofLangGenerated/T.lean').existsSync(), isTrue);
      expect(
        File('$dir/ProofLangGenerated/T.lean.prooflang.map.json').existsSync(),
        isTrue,
      );
      expect(
        File('$dir/ProofLangGenerated.lean').readAsStringSync(),
        contains('import ProofLangGenerated.T'),
      );
    });

    test('Lean is never started on input an earlier phase rejected', () async {
      write('Bad.prooflang', 'theorem t: nope\n');
      final (code, out, _) = await run(['build', tmp.path]);
      expect(code, 1);
      expect(out, contains('error[PL2006]'));
      expect(out, contains('Stopped before Lean'));
      expect(Directory('${tmp.path}/generated').existsSync(), isFalse);
    });

    test('explain shows statement, hash, dependencies and Lean', () async {
      final (code, out, _) = await run([
        'explain',
        'distance_nonnegative',
        'example/benchmark',
      ]);
      expect(code, 0, reason: out);
      expect(out, contains('theorem Benchmark.Distance.distance_nonnegative'));
      expect(
        out,
        contains('statement:  a: Point, b: Point ⊢ Distance(a, b) ≥ 0'),
      );
      expect(out, contains('hash:       pl1:'));
      expect(out, contains('Benchmark.Distance.Distance'));
      expect(
        out,
        contains('theorem distance_nonnegative (a : Benchmark.Distance.Point)'),
      );
    });

    test('explain reports unknown names', () async {
      final (code, _, err) = await run([
        'explain',
        'no_such_theorem',
        'example/benchmark',
      ]);
      expect(code, 1);
      expect(err, contains("no declaration named 'no_such_theorem'"));
    });
  });

  group('check', () {
    test('the benchmark checks cleanly through every phase', () async {
      final (code, out, _) = await run(['check', 'example/benchmark']);
      expect(code, 0);
      expect(
        out,
        contains(
          '20 modules checked (phases: parse, semantic, type): 0 errors',
        ),
      );
    });

    test('the example project resolves its imports', () async {
      final (code, out, _) = await run(['check', 'example/prooflang_project']);
      expect(code, 0);
      expect(out, contains('4 modules checked'));
    });

    test('semantic and type errors name their phase', () async {
      final f = write(
        'bad.prooflang',
        'theorem a: undefined_thing\ntheorem b(x ∈ ℕ): x + 1\n',
      );
      final (code, out, _) = await run(['check', f.path]);
      expect(code, 1);
      expect(out, contains('error[PL2006]'));
      expect(out, contains('= phase: semantic'));
      expect(out, contains('error[PL3009]'));
      expect(out, contains('= phase: type'));
    });

    test('informational diagnostics only with --info', () async {
      final f = write('open.prooflang', 'theorem t: true\n');
      final (code, out, _) = await run(['check', f.path]);
      expect(code, 0);
      expect(out, isNot(contains('PL2018')));
      final (_, withInfo, _) = await run(['check', '--info', f.path]);
      expect(withInfo, contains('info[PL2018]'));
    });

    test('errors exit 1 and are labelled with their phase', () async {
      final f = write('bad.prooflang', 'theorem t: 0 < x > 1\n');
      final (code, out, _) = await run(['check', f.path]);
      expect(code, 1);
      expect(out, contains('error[PL1101]'));
      expect(out, contains('= phase: parse'));
      expect(out, contains('1 error'));
    });

    test('JSON output', () async {
      final f = write('bad.prooflang', 'theorem t P\n');
      final (code, out, _) = await run(['check', '--format', 'json', f.path]);
      expect(code, 1);
      final json = jsonDecode(out) as Map;
      expect(json['phases'], ['parse', 'semantic', 'type']);
      final module = (json['modules'] as List).single as Map;
      expect(module['ok'], isFalse);
      final d = (json['diagnostics'] as List).single as Map;
      expect(d['code'], 'PL1103');
      expect(d['phase'], 'parse');
    });

    test('missing path', () async {
      final (code, _, err) = await run(['check', '${tmp.path}/nope']);
      expect(code, 1);
      expect(err, contains('no such file or directory'));
    });

    test('usage error exits 64', () async {
      final (code, _, err) = await run(['check']);
      expect(code, 64);
      expect(err, contains('at least one file'));
    });
  });

  group('inspect', () {
    test('ast', () async {
      final f = write('a.prooflang', 'theorem t: a = a\n');
      final (code, out, _) = await run(['inspect', f.path, '--no-spans']);
      expect(code, 0);
      expect(out, contains('TheoremDecl'));
      expect(out, contains('op: eq'));
      expect(out, isNot(contains('@1:')));
    });

    test('tokens', () async {
      final f = write('a.prooflang', 'theorem t: a ∧ b\n');
      final (code, out, _) = await run([
        'inspect',
        f.path,
        '--format',
        'tokens',
      ]);
      expect(code, 0);
      expect(out, contains('1:14\tand(∧)'));
      expect(out, contains('EOF'));
    });

    test('diagnostics go to stderr and exit 1', () async {
      final f = write('a.prooflang', 'theorem t a\n');
      final (code, _, err) = await run(['inspect', f.path]);
      expect(code, 1);
      expect(err, contains('PL1103'));
    });

    const positiveProduct = 'example/benchmark/05_positive_product.prooflang';

    test('ir: versioned JSON with hashes', () async {
      final (code, out, _) = await run([
        'inspect',
        positiveProduct,
        '--format',
        'ir',
      ]);
      expect(code, 0);
      final json = jsonDecode(out) as Map;
      // 2 since 0.28.0 (an `obtain` step's `hypotheses`).
      expect(json['version'], 2);
      expect(json['module'], 'Benchmark.PositiveProduct');
      final decl = (json['declarations'] as List).single as Map;
      expect(decl['kind'], 'theorem');
      expect(decl['hash'], startsWith('pl1:'));
      expect(decl['proof'], {'kind': 'strategy', 'name': 'automatic'});
    });

    test('obligations: a sequent an agent can read without Lean', () async {
      final (code, out, _) = await run([
        'inspect',
        positiveProduct,
        '--format',
        'obligations',
      ]);
      expect(code, 0);
      final o = ((jsonDecode(out) as Map)['obligations'] as List).single as Map;
      expect(o['origin'], {'kind': 'theorem', 'name': 'positive_product'});
      expect(
        [for (final c in o['context'] as List) '${c['name']}: ${c['type']}'],
        ['a: ℝ', 'b: ℝ', 'h₁: a > 0', 'h₂: b > 0'],
      );
      expect((o['goal'] as Map)['pretty'], 'a * b > 0');
      expect(o['status'], 'candidate');
    });

    // Axioms are used by proofs, which only Lean resolves (Phase 3), so a
    // statement-level dependency list is what Phase 2 can report.
    test('dependencies: the constants a statement uses', () async {
      final f = write(
        'ax.prooflang',
        'definition uses_big → Prop: ∀ n ∈ ℕ: n ≥ 0\n'
            'theorem t: uses_big\n',
      );
      final (code, out, _) = await run([
        'inspect',
        f.path,
        '--format',
        'dependencies',
      ]);
      expect(code, 0);
      final decls = (jsonDecode(out) as Map)['declarations'] as List;
      final t = decls.cast<Map>().singleWhere((d) => d['name'] == 't');
      expect(t['statementDeps'], ['ax.uses_big']);
    });
  });
}
