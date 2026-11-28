// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Indexed families, mutual inductives, and `termination_by` /
/// `decreasing by:`.
void main() {
  String lean(String source) {
    final c = compileOne(source);
    expectClean(c);
    final env = c.environment;
    return LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
  }

  const vec =
      'inductive Vec(α: Type) → ℕ → Type:\n'
      '    nil → Vec(α, 0)\n'
      '    cons({n: ℕ}, x ∈ α, xs: Vec(α, n)) → Vec(α, n + 1)\n';

  const parity =
      'mutual inductive IsEven → ℕ → Prop:\n'
      '    zero → IsEven(0)\n'
      '    succ_odd(n ∈ ℕ, h: IsOdd(n)) → IsEven(n + 1)\n'
      '\n'
      'mutual inductive IsOdd → ℕ → Prop:\n'
      '    succ_even(n ∈ ℕ, h: IsEven(n)) → IsOdd(n + 1)\n';

  const log2 =
      'definition log2(n ∈ ℕ) → ℕ:\n'
      '    if n ≤ 1 then 0 else 1 + log2(n / 2)\n'
      '    termination_by n\n'
      '    decreasing by: omega\n';

  test('round-trip through the canonical printer', () {
    for (final src in [vec, parity, log2]) {
      final r = parseString(src);
      expect(r.diagnostics, isEmpty, reason: src);
      final printed = const AstPrinter().printModule(r.module);
      expect(printed, src);
      expect(parseString(printed).module, r.module);
    }
  });

  test('`{n ∈ ℕ}` is the implicit `{n: ℕ}`', () {
    expect(
      parseString(vec.replaceFirst('{n: ℕ}', '{n ∈ ℕ}')).module,
      parseString(vec).module,
    );
  });

  group('indexed families', () {
    test('the IR has the type and each constructor\'s result', () {
      final c = compileOne(vec);
      expectClean(c);
      final t = declNamed(c, 'M', 'Vec') as IrInductive;
      expect(t.indexed, isTrue);
      expect(t.constructors.every((k) => k.result != null), isTrue);
    });

    test('a constructor must build the type it belongs to', () {
      final c = compileOne(
        'inductive V → (ℕ → Type):\n'
        '    bad → ℕ\n',
      );
      expect(errorCodes(c), contains(TypeCodes.typeMismatch.id));
    });

    test('an indexed family\'s constructor must state its result', () {
      final c = compileOne(
        'inductive V → (ℕ → Type):\n'
        '    bad\n',
      );
      expect(errorCodes(c), contains(SemanticCodes.unsupportedConstruct.id));
    });

    test('patterns match whatever the index (Lean refines it)', () {
      expectClean(
        compileOne(
          '$vec'
          'definition head({n ∈ ℕ}, v: Vec(α, n + 1)) → α:\n'
          '    match v:\n'
          '        cons(x, _) ↦ x\n',
        ),
      );
    });

    test('a plain inductive hashes as before', () {
      expect(
        hashOf('inductive T:\n    a\n    b(n ∈ ℕ)', 'T'),
        isNot(hashOf('inductive T → Type:\n    a → T\n    b(n ∈ ℕ) → T', 'T')),
      );
    });

    test('the generated Lean states the type and each result', () {
      final out = lean(vec);
      expect(out, contains('inductive Vec (α : Type) : ℕ → Type where'));
      expect(out, contains('  | nil : Vec α 0'));
      expect(
        out,
        contains('  | cons {n : ℕ} (x : α) (xs : Vec α n) : Vec α (n + 1)'),
      );
    });
  });

  group('mutual inductives', () {
    test('members refer to each other', () {
      expectClean(compileOne(parity));
    });

    test('without `mutual`, a forward reference is an error', () {
      final c = compileOne(parity.replaceAll('mutual ', ''));
      expect(errorCodes(c), contains(SemanticCodes.unknownName.id));
    });

    test('the generated Lean wraps the group in mutual … end', () {
      final out = lean(parity);
      expect(
        out,
        matches(
          RegExp(
            r'mutual\ninductive IsEven[\s\S]*inductive IsOdd[\s\S]*\nend\n',
          ),
        ),
      );
    });
  });

  test('termination_by and decreasing by: reach Lean', () {
    final out = lean(log2);
    expect(out, contains('termination_by n\ndecreasing_by\n  omega\n'));
  });

  test('termination clauses do not change the meaning (hash)', () {
    expect(
      hashOf(log2, 'log2'),
      hashOf(
        'definition log2(n ∈ ℕ) → ℕ: if n ≤ 1 then 0 else 1 + log2(n / 2)',
        'log2',
      ),
    );
  });
}
