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
  }) {
    final v = verifyModule(
      out,
      ModuleCompileResult(messages: messages, exitCode: exitCode),
      source: source,
      declaredAxioms: declared,
    );
    return {for (final r in v.records) r.declaration.split('.').last: r};
  }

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
      expect(r.obligationId, startsWith('pl1:'));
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
