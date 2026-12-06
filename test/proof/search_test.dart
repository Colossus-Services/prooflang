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
    // The trailing string is the obligation id, the key for script reuse.
    expect(
      out.text,
      contains(
        '  set_option maxHeartbeats 0 in prooflang_search 4 20000 "pl2:',
      ),
    );
    expect(out.text, contains('import ${LeanNames.searchModule}\n'));
    expect(out.generatedImports, contains(LeanNames.searchModule));
  });

  test('defaults: depth 3, 30 s', () {
    final out = generate(
      'theorem t(n ∈ ℕ): n + 0 = n\nproof t: strategy search\n',
    );
    expect(out.text, contains('prooflang_search 3 30000 "'));
  });

  test('the lemma index and the goal\'s definitions feed the search', () {
    final out = generate(
      'definition double(n ∈ ℕ) → ℕ: n + n\n'
      'theorem d(n ∈ ℕ): double(n) = 2 * n\n'
      'proof d: strategy simplify(using = [double])\n'
      'theorem p(n ∈ ℕ): double(n) + n = 3 * n\n'
      'proof p: strategy search\n',
    );
    expect(out.text, contains('prooflang_search 3 30000 [M.d, M.double] "'));
  });

  test('lemmas that conclude the goal come before the rewrite rules '
      '(0.40.0)', () {
    // `bound` concludes `a ≤ b`-shaped goals (applied); `d` is a rewrite
    // rule for `double` (indexed). The search tries them in this order,
    // every `apply` before any rewrite.
    final out = generate(
      'definition double(n ∈ ℕ) → ℕ: n + n\n'
      'theorem d(n ∈ ℕ): double(n) = 2 * n\n'
      'proof d: strategy simplify(using = [double])\n'
      'theorem bound(a, b ∈ ℕ, h: a + 1 ≤ b): double(a) ≤ double(b)\n'
      'proof bound: by: unfold double; omega\n'
      'theorem p(x, y ∈ ℕ, h: x + 1 ≤ y, k: y ≤ 5): double(x) ≤ double(y)\n'
      'proof p: strategy search\n',
    );
    final call = RegExp(r'prooflang_search 3 30000 \[([^\]]*)\]')
        .firstMatch(out.text)!
        .group(1)!;
    final lemmas = call.split(', ');
    expect(lemmas, containsAll(['M.bound', 'M.d']));
    expect(lemmas.indexOf('M.bound'), lessThan(lemmas.indexOf('M.d')));
  });

  test('the search tries apply first, the expensive steps last, on a '
      'smaller budget (0.40.0)', () {
    final source = File('lib/src/lean/ProofLangSearch.lean').readAsStringSync();
    // The order of a node's steps.
    expect(
      source,
      contains(
        'let cheap := cheapSteps.toArray ++ (← goalSteps) ++ lemmaCheap',
      ),
    );
    expect(
      source,
      contains('let expensive := lemmaExpensive ++ expensiveSteps.toArray'),
    );
    expect(source, contains('def expensiveHeartbeats : Nat := 8000'));
    // Cheap before expensive, each with its budget: the expensive ones on
    // the full budget at the root, the smaller one deeper.
    expect(
      source,
      contains(
        'let deep := if node.script.isEmpty then stepHeartbeats '
        'else expensiveHeartbeats\n',
      ),
    );
    expect(
      source,
      contains(
        'let steps := cheap.map (·, stepHeartbeats) ++ '
        'expensive.map (·, deep)\n',
      ),
    );
    expect(
      source,
      contains('"simp", "simp_all", "ring_nf", "nlinarith", "aesop"'),
    );
  });

  group('script reuse', () {
    const source = 'theorem t(n ∈ ℕ): n + 0 = n\nproof t: strategy search\n';

    /// The obligation id the search is keyed by, read from the call.
    String keyOf(String lean) =>
        RegExp(r'prooflang_search 3 30000 "([^"]+)"').firstMatch(lean)![1]!;

    LeanModuleOutput generateWith(Map<String, String> known) {
      final c = compileOne(source);
      final env = c.environment;
      return LeanCodegen(
        typeOf: (r) => env[r]?.type,
        structureOf: env.structure,
        externOf: env.extern,
        planner: ProofPlanner(),
        knownSearchScripts: known,
      ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang');
    }

    test('the key is the obligation id, stable across builds', () {
      final key = keyOf(generateWith(const {}).text);
      expect(key, startsWith('pl2:'));
      expect(keyOf(generateWith(const {}).text), key);
    });

    test('a known script is replayed first, the search kept as fallback', () {
      final key = keyOf(generateWith(const {}).text);
      final text = generateWith({key: 'intro h; simp'}).text;
      expect(
        text,
        contains(
          // The heartbeat limit is lifted for the replay too.
          '  set_option maxHeartbeats 0 in first\n'
          '    | (intro h; simp; done)\n'
          '    | (prooflang_search 3 30000 "$key")\n',
        ),
      );
    });

    test('a script for another obligation is not used', () {
      final text = generateWith({'pl2:other': 'rfl'}).text;
      expect(text, isNot(contains('(rfl; done)')));
    });

    test('a keyed found-message feeds the store', () {
      final c = compileOne(source);
      final out = generateWith(const {});
      final key = keyOf(out.text);
      final line =
          out.text
              .split('\n')
              .indexWhere((l) => l.contains('prooflang_search')) +
          1;
      final v = verifyModule(
        out,
        ModuleCompileResult(
          messages: [
            LeanMessage(
              severity: 'information',
              line: line,
              column: 2,
              text: 'ProofLang search found ($key): intro h; simp',
            ),
          ],
          exitCode: 0,
        ),
        source: c.graph['M']!.parsed.file,
        declaredAxioms: const {},
      );
      expect(v.foundScripts, {key: 'intro h; simp'});
      // The record and the hint read the script, not the key.
      expect(v.records.single.searchScripts, ['intro h; simp']);
    });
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

  test('a malformed search store is ignored, not a crash', () async {
    final tmp = Directory.systemTemp.createTempSync('prooflang_search_');
    addTearDown(() => tmp.deleteSync(recursive: true));
    File('${tmp.path}/S.prooflang').writeAsStringSync(
      'module S\ntheorem t(n ∈ ℕ): n + 0 = n\nproof t: strategy search\n',
    );
    final out = StringBuffer();
    expect(await runCli(['export-lean', tmp.path], out: out, err: out), 0);
    // The obligation's real key, so codegen actually reads the bad entry
    // (a lazy `cast` view would only throw then).
    final lean = File('${leanOutputDir(tmp.path)}/ProofLangGenerated/S.lean')
        .readAsStringSync();
    final key = RegExp(r'"(pl2:[0-9a-f]+)"').firstMatch(lean)![1]!;
    // A non-string script: the store must be rejected as a whole.
    File('${leanOutputDir(tmp.path)}/.prooflang-search.json').writeAsStringSync(
      '{"version": 1, "toolchain": "${LeanToolchain.identity}", '
      '"scripts": {"$key": 1}}',
    );
    final code = await runCli(['export-lean', tmp.path], out: out, err: out);
    expect(code, 0, reason: '$out');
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

  group('lemma discovery by shape', () {
    /// The lemma list of the search call for theorem [name].
    List<String> offered(String source, String name) {
      final lines = generate(source).text.split('\n');
      final start = lines.indexWhere((l) => l.startsWith('theorem $name '));
      final call = lines
          .skip(start)
          .firstWhere((l) => l.contains('prooflang_search'));
      final list = RegExp(r'\[([^\]]*)\]').firstMatch(call);
      return list == null ? const [] : list[1]!.split(', ');
    }

    test('a theorem concluding the goal\'s shape is offered for apply', () {
      // `le_double` is no rewrite rule (it is a `≤`), so only its shape —
      // `?n ≤ double(?n)` — makes it a candidate for `m + 1 ≤ double(m + 1)`.
      final lemmas = offered(
        'definition double(n ∈ ℕ) → ℕ: n + n\n'
            'theorem le_double(n ∈ ℕ): n ≤ double(n)\n'
            'proof le_double: by: unfold double; omega\n'
            'theorem lt_double(n ∈ ℕ): n < double(n) + 1\n'
            'proof lt_double: by: unfold double; omega\n'
            'theorem t(m ∈ ℕ): m + 1 ≤ double(m + 1)\n'
            'proof t: strategy search\n',
        't',
      );
      expect(lemmas, contains('M.le_double'));
      // A different relation is a different shape.
      expect(lemmas, isNot(contains('M.lt_double')));
    });

    test('a conclusion of variables only is too general to offer', () {
      final lemmas = offered(
        'theorem sym(a, b ∈ ℕ, h: b = a): a = b\n'
            'proof sym: by: exact h.symm\n'
            'theorem t(x ∈ ℕ): x * 1 = x\n'
            'proof t: strategy search\n',
        't',
      );
      expect(lemmas, isNot(contains('M.sym')));
    });

    test('lemmas whose hypotheses the context provides come first', () {
      // Both conclude `?a ∣ ?b * ?c`-shaped goals; only `dvd_mul_of_left`'s
      // hypothesis `a ∣ b` is in t's context.
      final lemmas = offered(
        'theorem dvd_mul_any(a, b, c ∈ ℕ, h: a = 1): a ∣ b * c\n'
            'proof dvd_mul_any: by: subst h; exact one_dvd _\n'
            'theorem dvd_mul_of_left(a, b, c ∈ ℕ, h: a ∣ b): a ∣ b * c\n'
            'proof dvd_mul_of_left: by: exact Dvd.dvd.mul_right h c\n'
            // Not `x ∣ y * z`: that would be `dvd_mul_of_left` itself, which
            // direct resolution cites without any search.
            'theorem t(x, y, z ∈ ℕ, hxy: x ∣ y): x ∣ y * (z + 1)\n'
            'proof t: strategy search\n',
        't',
      );
      expect(lemmas.take(2), ['M.dvd_mul_of_left', 'M.dvd_mul_any']);
    });

    test('a variables-only conclusion needs all its hypotheses matched', () {
      // `large` concludes just `p ≥ n`: offered where the goal supplies
      // `Prime(p)` and `p ∣ n! + 1`, not to every `≥` goal.
      const lemma =
          'theorem large(n, p ∈ ℕ, hp: Prime(p), hd: p ∣ n! + 1): p ≥ n\n'
          'proof large: by: sorry\n';
      expect(
        offered(
          // The extra `p > 0` keeps the sequent from being `large`'s own
          // (which direct resolution would cite without a search).
          '${lemma}theorem t(n ∈ ℕ): '
              '∀ p ∈ ℕ: p > 0 → Prime(p) → p ∣ n! + 1 → p ≥ n\n'
              'proof t: strategy search\n',
          't',
        ),
        contains('M.large'),
      );
      expect(
        offered(
          '${lemma}theorem u(x, y ∈ ℕ, h: Prime(x)): x + y ≥ y\n'
              'proof u: strategy search\n',
          'u',
        ),
        isNot(contains('M.large')),
      );
    });

    test('a theorem is never offered to its own search', () {
      final lemmas = offered(
        'definition double(n ∈ ℕ) → ℕ: n + n\n'
            'theorem t(m ∈ ℕ): m ≤ double(m)\n'
            'proof t: strategy search\n',
        't',
      );
      expect(lemmas, isNot(contains('M.t')));
    });
  });
}
