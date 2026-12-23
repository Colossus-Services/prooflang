// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/ir/ir_decl.dart';
import 'package:prooflang/src/ir/ir_term.dart';
import 'package:prooflang/src/lean/lean_codegen.dart';
import 'package:prooflang/src/lean/lean_messages.dart';
import 'package:prooflang/src/lean/lean_names.dart';
import 'package:prooflang/src/lean/verification.dart';
import 'package:prooflang/src/proof/proof_planner.dart';
import 'package:prooflang/src/source/source_file.dart';
import 'package:test/test.dart';

import '../semantics/support.dart';

/// The verification rules, driven with fabricated Lean output so every path
/// to "not verified" is pinned without needing a toolchain. The `lean`-tagged
/// tests (`build_lean_test.dart`) check the same rules against real Lean.
void main() {
  late LeanModuleOutput out;
  late SourceFile source;

  setUp(() {
    final c = compileOne(
      'theorem good(x ∈ ℕ): x + 0 = x\nproof good: strategy automatic\n'
      'theorem bad: 1 = 2\nproof bad: by: norm_num\n'
      'theorem open_one: true\n',
    );
    final env = c.environment;
    out = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang');
    source = c.graph['M']!.parsed.file;
  });

  LeanMessage axioms(String decl, List<String> axioms) => LeanMessage(
    severity: 'information',
    line: 99,
    column: 0,
    text: axioms.isEmpty
        ? "'M.$decl' does not depend on any axioms"
        : "'M.$decl' depends on axioms: [${axioms.join(', ')}]",
  );

  /// 1-based line of the generated Lean that is exactly [line] once trimmed
  /// (a substring match would also hit the portfolio's `norm_num`).
  int lineOf(String line) {
    final i = out.text.split('\n').indexWhere((l) => l.trim() == line);
    expect(i, isNonNegative, reason: 'no line "$line"');
    return i + 1;
  }

  Map<String, VerificationRecord> verify(
    List<LeanMessage> messages, {
    int exitCode = 0,
    Set<String> declared = const {},
    Map<String, List<String>> stubbedAxioms = const {},
  }) {
    final v = verifyModule(
      out,
      ModuleCompileResult(messages: messages, exitCode: exitCode),
      source: source,
      declaredAxioms: declared,
      stubbedAxioms: stubbedAxioms,
    );
    return {for (final r in v.records) r.declaration.split('.').last: r};
  }

  group('incremental (0.67.0)', () {
    test("a stub among a theorem's axioms stands for the stub's own", () {
      // `good` cites `M.lemma`, written as an axiom this time; it was
      // verified with `propext`, and `Classical.choice` is good's own.
      final r = verify(
        [
          axioms('good', ['Classical.choice', 'M.lemma']),
          axioms('bad', []),
          axioms('open_one', ['sorryAx']),
        ],
        // Keyed as `buildLean` keys it: `lemma` is a word of Mathlib's, so
        // the stub is declared `«lemma»`, and Lean reports it unquoted.
        stubbedAxioms: {
          LeanNames.declaration(const ConstRef('M', 'lemma')): [
            'propext',
            'Classical.choice',
          ],
        },
      );
      expect(r['good']!.status, VerificationStatus.verified);
      expect(r['good']!.axioms, ['Classical.choice', 'propext']);
    });

    test('without the stub known, its name is an undeclared axiom', () {
      final r = verify([
        axioms('good', ['M.lemma']),
        axioms('bad', []),
        axioms('open_one', ['sorryAx']),
      ]);
      expect(r['good']!.status, VerificationStatus.failed);
      expect(r['good']!.reason, contains('undeclared axioms: M.«lemma»'));
    });

    test('a stubbed theorem is an axiom of its statement, with no audit', () {
      final c = compileOne(
        'theorem good(x ∈ ℕ): x + 0 = x\nproof good: strategy automatic\n'
        'theorem bad: 1 = 2\nproof bad: by: norm_num\n',
      );
      final env = c.environment;
      final stubbed = LeanCodegen(
        typeOf: (r) => env[r]?.type,
        structureOf: env.structure,
        externOf: env.extern,
        planner: ProofPlanner(),
        stubbedTheorems: {const ConstRef('M', 'good')},
      ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang');
      expect(stubbed.text, contains('axiom good (x : ℕ) :\n    (x + 0) = x'));
      expect(stubbed.audits.map((a) => a.leanName), ['M.bad']);
      expect(stubbed.text, isNot(contains('#print axioms M.good')));
    });

    test('the module ran to its end only with the marker and no module '
        'error', () {
      ModuleVerification run(List<LeanMessage> messages) => verifyModule(
        out,
        ModuleCompileResult(messages: messages, exitCode: 0),
        source: source,
        declaredAxioms: const {},
      );
      final marker = LeanMessage(
        severity: 'information',
        line: 200,
        column: 0,
        text: '"$moduleEndMarker"',
      );
      final audits = [axioms('good', []), axioms('bad', [])];
      expect(run([...audits, marker]).ranToEnd, isTrue);
      // Killed before the end: no marker.
      expect(run(audits).ranToEnd, isFalse);
      // An error outside any audited declaration (line 1: the header).
      final moduleError = LeanMessage(
        severity: 'error',
        line: 1,
        column: 0,
        text: 'unterminated comment',
      );
      expect(run([...audits, moduleError, marker]).ranToEnd, isFalse);
    });

    test('a record round-trips its reused mark, only when set', () {
      final reused = VerificationRecord(
        obligationId: 'o',
        declaration: 'M.good',
        leanName: 'M.good',
        status: VerificationStatus.verified,
        reused: true,
      );
      expect(VerificationRecord.fromJson(reused.toJson()).reused, isTrue);
      final fresh = VerificationRecord.fromJson(
        (reused.toJson()..remove('reused')),
      );
      expect(fresh.reused, isFalse);
      expect(fresh.toJson().containsKey('reused'), isFalse);
    });
  });

  test('standard axioms only: verified', () {
    final r = verify([
      axioms('good', ['propext']),
      axioms('bad', []),
      axioms('open_one', ['sorryAx']),
    ]);
    expect(r['good']!.status, VerificationStatus.verified);
    expect(r['bad']!.status, VerificationStatus.verified);
  });

  test('a Lean error inside a declaration fails only that declaration', () {
    final r = verify([
      LeanMessage(
        severity: 'error',
        line: lineOf('norm_num'),
        column: 4,
        text: 'unsolved goals\n⊢ False',
      ),
      axioms('good', []),
      axioms('bad', ['propext', 'sorryAx']),
      axioms('open_one', ['sorryAx']),
    ], exitCode: 1);
    expect(r['good']!.status, VerificationStatus.verified);
    expect(r['bad']!.status, VerificationStatus.failed);
    expect(r['bad']!.reason, contains('unsolved goals'));
  });

  test('sorry without a proof is open; with a proof it is a failure', () {
    final r = verify([
      axioms('good', ['sorryAx']),
      axioms('bad', []),
      axioms('open_one', ['sorryAx']),
    ]);
    expect(r['open_one']!.status, VerificationStatus.open);
    expect(r['good']!.status, VerificationStatus.failed);
    expect(r['good']!.reason, contains('sorry'));
  });

  test('an undeclared axiom fails; a declared ProofLang axiom is assumed', () {
    final undeclared = verify([
      axioms('good', ['Foo.evil']),
      axioms('bad', []),
      axioms('open_one', ['sorryAx']),
    ]);
    expect(undeclared['good']!.status, VerificationStatus.failed);
    expect(undeclared['good']!.reason, contains('Foo.evil'));

    final declared = verify(
      [
        axioms('good', ['M.myAxiom', 'propext']),
        axioms('bad', []),
        axioms('open_one', ['sorryAx']),
      ],
      declared: {'M.myAxiom'},
    );
    expect(declared['good']!.status, VerificationStatus.verified);
    expect(declared['good']!.assumedAxioms, ['M.myAxiom']);
  });

  test('a missing audit result is a failure, never a pass', () {
    final r = verify([axioms('bad', [])]);
    expect(r['good']!.status, VerificationStatus.failed);
    expect(r['good']!.reason, contains('audit'));
  });

  test('an error outside every declaration fails the whole module', () {
    final r = verify([
      const LeanMessage(
        severity: 'error',
        line: 3,
        column: 0,
        text: 'bad import',
      ),
      axioms('good', []),
      axioms('bad', []),
      axioms('open_one', []),
    ], exitCode: 1);
    expect(
      r.values.map((x) => x.status),
      everyElement(VerificationStatus.failed),
    );
  });

  test('an error in a non-audited declaration fails the whole module', () {
    // An extern whose declared type Lean rejects: the theorem using it
    // compiles against Lean's real constant, but its ProofLang reading is
    // wrong, so it must not be verified.
    final c = compileOne(
      'extern NatPrime(p ∈ ℕ) → ℕ = Nat.Prime\n'
      'theorem t: NatPrime(2) = NatPrime(2)\nproof t: by: rfl\n',
    );
    final env = c.environment;
    final ext = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang');
    final checkLine =
        ext.text.split('\n').indexWhere((l) => l.trim() == 'Nat.Prime p') + 1;
    expect(checkLine, greaterThan(0));
    final v = verifyModule(
      ext,
      ModuleCompileResult(
        messages: [
          LeanMessage(
            severity: 'error',
            line: checkLine,
            column: 2,
            text: 'type mismatch',
          ),
          const LeanMessage(
            severity: 'information',
            line: 99,
            column: 0,
            text: "'M.t' depends on axioms: [propext]",
          ),
        ],
        exitCode: 1,
      ),
      source: c.graph['M']!.parsed.file,
      declaredAxioms: const {},
    );
    expect(v.records.single.status, VerificationStatus.failed);
    expect(v.records.single.reason, contains('type mismatch'));
  });

  test(
    'a failed import or a timeout fails everything, with one diagnostic',
    () {
      for (final result in [
        ModuleCompileResult(
          messages: const [],
          exitCode: -1,
          failedImport: 'X',
        ),
        ModuleCompileResult(messages: const [], exitCode: -1, timedOut: true),
      ]) {
        final v = verifyModule(
          out,
          result,
          source: source,
          declaredAxioms: const {},
        );
        expect(
          v.records.map((r) => r.status),
          everyElement(VerificationStatus.failed),
        );
        expect(v.diagnostics, hasLength(1));
      }
    },
  );

  test(
    'records are keyed to obligations and the toolchain, and round-trip',
    () {
      final r = verify([
        axioms('good', []),
        axioms('bad', []),
        axioms('open_one', ['sorryAx']),
      ])['good']!;
      expect(r.obligationId, startsWith('pl2:'));
      expect(r.toolchain, contains('v4.36.0'));
      expect(VerificationRecord.fromJson(r.toJson()).toJson(), r.toJson());
    },
  );

  test('every obligation has exactly one audit target', () {
    expect(out.audits.map((a) => a.leanName), [
      'M.good',
      'M.bad',
      'M.open_one',
    ]);
    expect(out.audits.last.plan, isA<SorryPlan>());
    expect(out.audits.first.obligation.origin, isA<TheoremOrigin>());
  });

  test('a tactic error maps to the exact ProofLang position', () {
    final leanLine = lineOf('norm_num');
    final span = out.sourceMap.map(leanLine, 4)!;
    expect(span.text, 'norm_num');
    // Line 5: `compileOne` prepends `module M`.
    expect(span.startLocation.line, 5);
  });

  test('an error in a claim’s proof maps to the claim (0.37.0)', () {
    // The claim `two` Lean cannot close: its portfolio's lines map to the
    // claim's span, not to the theorem's.
    final c = compileOne(
      'theorem steps(a ∈ ℕ): a = a\n'
      'proof steps:\n'
      '    have one: a + 0 = a\n'
      '    have two: a = a + 1\n'
      '    strategy automatic\n',
    );
    final env = c.environment;
    final generated = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang');
    final lines = generated.text.split('\n');
    final have = lines.indexWhere((l) => l.trim().startsWith('have two'));
    expect(have, isNonNegative);
    // A line of the claim's portfolio, two below its `have`.
    final span = generated.sourceMap.map(have + 3, 8)!;
    expect(span.text, startsWith('have two: a = a + 1'));
    expect(generated.sourceMap.declarationAt(have + 3), 'M.steps');
  });

  test('a claim strategy automatic did not close is named, with what it '
      'tried (0.37.0)', () {
    final c = compileOne(
      'theorem steps(a ∈ ℕ): a = a\n'
      'proof steps:\n'
      '    have two: a = a + 1\n'
      '    strategy automatic\n',
    );
    final env = c.environment;
    final generated = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang');
    final lines = generated.text.split('\n');
    final have = lines.indexWhere((l) => l.trim().startsWith('have two'));
    // Lean's `first` reports the last alternative's error, on its line.
    final last = lines.indexWhere(
      (l) => l.trim() == '| (intros; field_simp; done)',
      have,
    );
    expect(last, greaterThan(have));
    ModuleVerification run({required bool explain}) => verifyModule(
      generated,
      ModuleCompileResult(
        messages: [
          LeanMessage(
            severity: 'error',
            line: last + 1,
            column: 8,
            text: '`field_simp` made no progress on the goal',
          ),
          LeanMessage(
            severity: 'information',
            line: 99,
            column: 0,
            text: "'M.steps' depends on axioms: [propext]",
          ),
        ],
        exitCode: 1,
      ),
      source: c.graph['M']!.parsed.file,
      declaredAxioms: const {},
      explain: explain,
    );
    final plain = run(explain: false);
    expect(
      plain.records.single.reason,
      startsWith('Lean, at claim two: `strategy automatic` did not close it ('),
    );
    expect(
      plain.records.single.reason,
      endsWith(
        'the last, `field_simp`: `field_simp` made no progress on the goal)',
      ),
    );
    expect(plain.diagnostics.single.hints, isEmpty);
    final explained = run(explain: true);
    final hints = explained.diagnostics.single.hints;
    expect(hints.first, 'tried: rfl');
    expect(hints, contains('tried: linarith'));
    expect(hints.last, 'tried: field_simp');
    // The diagnostic points at the claim.
    expect(
      explained.diagnostics.single.span.text,
      startsWith('have two: a = a + 1'),
    );
  });

  test('an earlier alternative that stopped the portfolio, an error on the '
      'claim itself, and a theorem’s own portfolio (0.37.0)', () {
    final c = compileOne(
      'theorem steps(a ∈ ℕ): a = a\n'
      'proof steps:\n'
      '    have two: a = a + 1\n'
      '    strategy automatic\n'
      'theorem plain(a ∈ ℕ): a = a + 1\n'
      'proof plain: strategy automatic\n',
    );
    final env = c.environment;
    final generated = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang');
    final lines = generated.text.split('\n');
    final have = lines.indexWhere((l) => l.trim().startsWith('have two'));
    final linarith = lines.indexWhere(
      (l) => l.trim() == '| (intros; linarith; done)',
      have,
    );
    final plain = lines.indexWhere((l) => l.contains('theorem plain'));
    final plainLast = lines.indexWhere(
      (l) => l.trim() == '| (intros; field_simp; done)',
      plain,
    );
    ModuleVerification run(int line, String text) => verifyModule(
      generated,
      ModuleCompileResult(
        messages: [
          LeanMessage(severity: 'error', line: line, column: 8, text: text),
          for (final d in ['steps', 'plain'])
            LeanMessage(
              severity: 'information',
              line: 99,
              column: 0,
              text: "'M.$d' depends on axioms: [propext]",
            ),
        ],
        exitCode: 1,
      ),
      source: c.graph['M']!.parsed.file,
      declaredAxioms: const {},
      explain: true,
    );

    // A heartbeat timeout escapes `first`: `linarith` stopped it, and only
    // the alternatives up to it ran.
    final timeout = run(linarith + 1, '(deterministic) timeout');
    final reason = timeout.records
        .firstWhere((r) => r.declaration.endsWith('steps'))
        .reason!;
    expect(reason, contains('`linarith` (alternative'));
    expect(reason, contains('stopped it: (deterministic) timeout'));
    final hints = timeout.diagnostics.single.hints;
    expect(hints.last, 'tried: linarith');
    expect(hints, isNot(contains('tried: field_simp')));

    // On the claim's own line (its statement): no portfolio ran.
    final statement = run(have + 1, 'unknown identifier');
    expect(statement.diagnostics.single.hints, isEmpty);
    expect(
      statement.diagnostics.single.message,
      'Lean, at claim two: unknown identifier',
    );

    // A theorem's own portfolio, no claim: still said as what it means.
    final own = run(plainLast + 1, '`field_simp` made no progress on the goal');
    expect(
      own.records.firstWhere((r) => r.declaration.endsWith('plain')).reason,
      startsWith('Lean: `strategy automatic` did not close it ('),
    );
  });

  group('Lean output parsing', () {
    test('JSON messages', () {
      final m = LeanMessage.tryParse(
        '{"severity":"error","pos":{"line":9,"column":29},"endPos":null,'
        '"data":"unsolved goals","kind":"Tactic.unsolvedGoals"}',
      )!;
      expect(
        (m.line, m.column, m.kind, m.isError),
        (9, 29, 'Tactic.unsolvedGoals', true),
      );
      expect(LeanMessage.tryParse('plain text'), isNull);
    });

    test('axiom reports', () {
      // Records compare lists by identity, so check the fields separately.
      final (name, axioms) = parseAxiomReport(
        "'A.b' depends on axioms: [propext, sorryAx]",
      )!;
      expect(name, 'A.b');
      expect(axioms, ['propext', 'sorryAx']);
      final none = parseAxiomReport("'A.b' does not depend on any axioms")!;
      expect(none.$1, 'A.b');
      expect(none.$2, isEmpty);
      expect(parseAxiomReport('something else'), isNull);
    });

    test('axiom reports name a reserved word as it is declared (0.134.0)', () {
      // Lean 4.36.0 prints `theorem «infix»` of namespace `N` unquoted; the
      // audit then "did not report on this declaration".
      expect(
        parseAxiomReport("'N.infix' does not depend on any axioms")!.$1,
        LeanNames.declaration(const ConstRef('N', 'infix')),
      );
      final (name, axioms) = parseAxiomReport(
        "'N.at' depends on axioms: [propext, N.to]",
      )!;
      expect(name, 'N.«at»');
      expect(axioms, ['propext', 'N.«to»']);
      // Quoted already: the same name.
      expect(LeanNames.fromLeanMessage('N.«at»'), 'N.«at»');
    });
  });

  test('Lean keywords used as names are escaped', () {
    expect(LeanNames.component('at'), '«at»');
    expect(LeanNames.component('positive_product'), 'positive_product');
    expect(
      LeanNames.declaration(const ConstRef('Main', 'calc')),
      'Main.«calc»',
    );
  });
}
