// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/diagnostics/diagnostic.dart';
import 'package:prooflang/src/ir/ir_term.dart';
import 'package:prooflang/src/semantics/project.dart';
import 'package:test/test.dart';

import 'support.dart';

void main() {
  group('module loading', () {
    test('imports are loaded and elaborated first', () {
      final c = compileSources(
        {
          'proj/Main.prooflang': 'import A.B\ntheorem t: two = two\n',
          'proj/A/B.prooflang': 'definition two → ℕ: 2\n',
        },
        project: true,
        entries: ['proj/Main.prooflang'],
      );
      expectClean(c);
      expect(c.graph.modules.map((m) => m.name), ['A.B', 'Main']);
      expect(c.elaboration.modules.map((m) => m.name), ['A.B', 'Main']);
    });

    test('in a project the header must match the path', () {
      final c = compileSources({
        'proj/A.prooflang': 'module Wrong\ntheorem t: true\n',
      }, project: true);
      expect(errorCodes(c), ['PL2001']);
    });

    test('loose files are named by their header', () {
      final c = compileSources({
        'proj/x/01_first.prooflang': 'module Lib\ndefinition k → ℕ: 1\n',
        'proj/x/02_second.prooflang':
            'module Use\nimport Lib\ntheorem t: k = k\n',
      });
      expectClean(c);
    });

    test('unknown module', () {
      final c = compileSources({
        'proj/Main.prooflang': 'import Nowhere\ntheorem t: true\n',
      }, project: true);
      expect(errorCodes(c), ['PL2005']);
      expect(c.diagnostics.first.hints.single, contains('Nowhere.prooflang'));
    });

    test('import cycle names the chain', () {
      final c = compileSources(
        {
          'proj/A.prooflang': 'import B\n',
          'proj/B.prooflang': 'import C\n',
          'proj/C.prooflang': 'import A\n',
        },
        project: true,
        entries: ['proj/A.prooflang'],
      );
      final d = c.diagnostics.singleWhere((d) => d.code.id == 'PL2004');
      expect(d.message, contains('A → B → C → A'));
    });

    test('a module with parse errors is skipped, and so are its importers', () {
      final c = compileSources(
        {
          'proj/Main.prooflang': 'import Bad\ntheorem t: x\n',
          'proj/Bad.prooflang': 'theorem broken P\n',
        },
        project: true,
        entries: ['proj/Main.prooflang'],
      );
      expect(errorCodes(c), ['PL1103']); // no semantic cascade for `x`
      expect(c.elaboration.skipped, ['Bad', 'Main']);
    });
  });

  group('name resolution', () {
    test('ambiguous unqualified name; qualified name resolves', () {
      final files = {
        'proj/A.prooflang': 'definition k → ℕ: 1\n',
        'proj/B.prooflang': 'definition k → ℕ: 2\n',
      };
      final ambiguous = compileSources(
        {
          ...files,
          'proj/Main.prooflang': 'import A\nimport B\ntheorem t: k = k\n',
        },
        project: true,
        entries: ['proj/Main.prooflang'],
      );
      expect(errorCodes(ambiguous), ['PL2003']);
      expect(ambiguous.diagnostics.first.message, contains('A.k and B.k'));

      final qualified = compileSources(
        {
          ...files,
          'proj/Main.prooflang': 'import A\nimport B\ntheorem t: A.k = B.k\n',
        },
        project: true,
        entries: ['proj/Main.prooflang'],
      );
      expectClean(qualified);
    });

    test('the current module shadows imports', () {
      final c = compileSources(
        {
          'proj/A.prooflang': 'definition k → ℕ: 1\n',
          'proj/Main.prooflang':
              'import A\ndefinition k → ℤ: 2\n'
              'theorem t: k = -1\n',
        },
        project: true,
        entries: ['proj/Main.prooflang'],
      );
      expectClean(c);
    });

    test('a non-imported module is not visible', () {
      final c = compileSources({
        'proj/A.prooflang': 'definition k → ℕ: 1\n',
        'proj/Main.prooflang': 'theorem t: k = k\n',
      }, project: true);
      expect(errorCodes(c), ['PL2006']);
    });

    test('use before declaration gets a hint', () {
      final c = compileOne('theorem t: k = k\ndefinition k → ℕ: 1\n');
      expect(errorCodes(c), ['PL2006']);
      expect(c.diagnostics.first.hints.single, contains('declared later'));
    });

    test('duplicate declaration points at the first one', () {
      final c = compileOne('definition k → ℕ: 1\ndefinition k → ℕ: 2\n');
      final d = c.diagnostics.singleWhere((d) => d.code.id == 'PL2002');
      expect(d.related.single.message, 'first declared here');
    });

    test('a failed declaration does not cascade into its users', () {
      final c = compileOne('definition bad → ℕ: nope\ntheorem t: bad = bad\n');
      expect(errorCodes(c), ['PL2006']); // only the unknown `nope`
    });

    test('shadowing a binder is a warning', () {
      final c = compileOne('theorem t: ∀ x ∈ ℕ: ∀ x ∈ ℕ: x = x\n');
      // Sorted by position: the open-obligation info sits on the theorem
      // name, before the inner `x`.
      expect(c.diagnostics.map((d) => (d.code.id, d.severity)), [
        ('PL2018', Severity.info),
        ('PL2014', Severity.warning),
      ]);
    });
  });

  group('proofs', () {
    test('a theorem without a proof is an open obligation (info)', () {
      final c = compileOne('theorem t: true\n');
      expect(errorCodes(c), isEmpty);
      expect(c.diagnostics.single.code.id, 'PL2018');
      final o = moduleNamed(c, 'M').obligations.single;
      expect(o.status.name, 'open');
    });

    test('proof of an unknown theorem, duplicate proof, non-theorem', () {
      final c = compileOne(
        'definition d → ℕ: 1\n'
        'theorem t: true\n'
        'proof nope: strategy automatic\n'
        'proof t: strategy automatic\n'
        'proof t: by: trivial\n'
        'proof d: strategy automatic\n',
      );
      expect(errorCodes(c), ['PL2007', 'PL2008', 'PL2007']);
    });

    test('strategy names and arguments are validated', () {
      final c = compileOne(
        'theorem a: true\nproof a: strategy magic\n'
        'theorem b: true\nproof b: strategy search(depth = 30s)\n'
        'theorem c: true\nproof c: strategy automatic(depth = 2)\n'
        'theorem d: true\nproof d: strategy search(depth = 3, timeout = 2m)\n',
      );
      expect(errorCodes(c), ['PL2009', 'PL2016', 'PL2016']);
    });
  });

  group('ProjectConfig', () {
    test('parses the TOML subset', () {
      final c = ProjectConfig.parse(
        '# comment\n[project]\nname = "demo" # trailing\nedition = 1\n'
        '[lean]\ntoolchain = "leanprover/lean4:v4.36.0"\nmathlib = "v4.36.0"\n',
        defaultName: 'x',
      );
      expect(c.name, 'demo');
      expect(c.edition, 1);
      expect(c.leanToolchain, 'leanprover/lean4:v4.36.0');
      expect(c.mathlib, 'v4.36.0');
    });

    test('rejects what it cannot parse instead of ignoring it', () {
      expect(
        () =>
            ProjectConfig.parse('[project]\nname = [1, 2]\n', defaultName: 'x'),
        throwsFormatException,
      );
    });
  });

  test('ConstRef identity', () {
    expect(const ConstRef('A', 'k'), const ConstRef('A', 'k'));
    expect(const ConstRef.std('ℕ').isStd, isTrue);
  });
}
