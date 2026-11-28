// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'dart:io';

import 'package:prooflang/prooflang.dart';
import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/cli/lean_commands.dart';
import 'package:test/test.dart';

import '../semantics/support.dart';

/// `strategy search(depth, timeout)`: the generated call to the Lean-side
/// `prooflang_search` tactic, the support module, and how a found script
/// is reported. (Real searches run in the `lean`-tagged tests.)
void main() {
  LeanModuleOutput generate(String source) {
    final c = compileOne(source);
    expectClean(c);
    final env = c.environment;
    return LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang');
  }

  test('search emits prooflang_search with its limits, and imports it', () {
    final out = generate(
      'theorem t(n ∈ ℕ): n + 0 = n\n'
      'proof t: strategy search(depth = 4, timeout = 20s)\n',
    );
    expect(
      out.text,
      contains('  set_option maxHeartbeats 0 in prooflang_search 4 20000\n'),
    );
    expect(out.text, contains('import ${LeanNames.searchModule}\n'));
    expect(out.generatedImports, contains(LeanNames.searchModule));
  });

  test('defaults: depth 3, 30 s', () {
    final out = generate(
      'theorem t(n ∈ ℕ): n + 0 = n\nproof t: strategy search\n',
    );
    expect(out.text, contains('prooflang_search 3 30000\n'));
  });

  test('the lemma index and the goal\'s definitions feed the search', () {
    final out = generate(
      'definition double(n ∈ ℕ) → ℕ: n + n\n'
      'theorem d(n ∈ ℕ): double(n) = 2 * n\n'
      'proof d: strategy simplify(using = [double])\n'
      'theorem p(n ∈ ℕ): double(n) + n = 3 * n\n'
      'proof p: strategy search\n',
    );
    expect(out.text, contains('prooflang_search 3 30000 [M.d, M.double]\n'));
  });

  test('a claim proved by search also needs the support module', () {
    final out = generate(
      'theorem t(n ∈ ℕ): n = n\n'
      'proof t:\n'
      '    have h: n + 0 = n\n'
      '        strategy search\n',
    );
    expect(out.generatedImports, contains(LeanNames.searchModule));
  });

  test('modules without search do not import it', () {
    final out = generate('theorem t(n ∈ ℕ): n = n\nproof t: by: rfl\n');
    expect(out.generatedImports, isNot(contains(LeanNames.searchModule)));
  });

  test('export-lean writes the support module into the project', () async {
    final tmp = Directory.systemTemp.createTempSync('prooflang_search_');
    addTearDown(() => tmp.deleteSync(recursive: true));
    File('${tmp.path}/S.prooflang').writeAsStringSync(
      'module S\ntheorem t(n ∈ ℕ): n + 0 = n\nproof t: strategy search\n',
    );
    final out = StringBuffer();
    final code = await runCli(['export-lean', tmp.path], out: out, err: out);
    expect(code, 0, reason: '$out');
    final support = File(
      '${leanOutputDir(tmp.path)}/${LeanNames.searchModuleFile}',
    );
    expect(support.existsSync(), isTrue);
    expect(
      support.readAsStringSync(),
      contains('syntax (name := prooflangSearch)'),
    );
  });

  test('several searches in one proof: every script is kept, in order', () {
    final c = compileOne(
      'theorem t(n ∈ ℕ): n = n\n'
      'proof t:\n'
      '    have a: n + 0 = n\n'
      '        strategy search\n'
      '    have b: 0 + n = n\n'
      '        strategy search\n',
    );
    final env = c.environment;
    final out = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang');
    final lines = out.text.split('\n');
    final searchLines = [
      for (var i = 0; i < lines.length; i++)
        if (lines[i].contains('prooflang_search')) i + 1,
    ];
    expect(searchLines, hasLength(2));
    final v = verifyModule(
      out,
      ModuleCompileResult(
        messages: [
          for (final (i, l) in searchLines.indexed)
            LeanMessage(
              severity: 'information',
              line: l,
              column: 4,
              text: 'ProofLang search found: step${i + 1}',
            ),
          const LeanMessage(
            severity: 'information',
            line: 99,
            column: 0,
            text: "'M.t' does not depend on any axioms",
          ),
        ],
        exitCode: 0,
      ),
      source: c.graph['M']!.parsed.file,
      declaredAxioms: const {},
    );
    expect(v.records.single.searchScripts, ['step1', 'step2']);
  });

  test('a found script becomes PL4003 and the record\'s search field', () {
    final c = compileOne(
      'theorem t(n ∈ ℕ): n + 0 = n\nproof t: strategy search\n',
    );
    final env = c.environment;
    final out = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang');
    final line =
        out.text.split('\n').indexWhere((l) => l.contains('prooflang_search')) +
        1;
    final v = verifyModule(
      out,
      ModuleCompileResult(
        messages: [
          LeanMessage(
            severity: 'information',
            line: line,
            column: 2,
            text: 'ProofLang search found: intro h; simp',
          ),
          const LeanMessage(
            severity: 'information',
            line: 99,
            column: 0,
            text: "'M.t' does not depend on any axioms",
          ),
        ],
        exitCode: 0,
      ),
      source: c.graph['M']!.parsed.file,
      declaredAxioms: const {},
    );
    final record = v.records.single;
    expect(record.status, VerificationStatus.verified);
    expect(record.searchScripts, ['intro h; simp']);
    expect(record.toJson()['search'], ['intro h; simp']);
    final found = v.diagnostics.singleWhere(
      (d) => d.code == ProofCodes.searchFound,
    );
    expect(found.hints.single, contains('by: intro h; simp'));
  });
}
