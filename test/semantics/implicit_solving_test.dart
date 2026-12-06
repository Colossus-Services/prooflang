// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Implicit arguments the checker solves as Lean's elaborator does (since
/// 0.69.0): a value of a type not known yet, applied, is a function's; and
/// an implicit argument's type is its solution's.
void main() {
  /// The implicit arguments of the first application of [name] in the
  /// statement of theorem `t` of [c].
  List<IrTerm> implicitArgs(Compilation c, String name) {
    final t = declNamed(c, 'M', 't') as IrTheorem;
    List<IrTerm>? found;
    visitTerm(t.statement, (x, _) {
      if (found != null) return;
      final (head, args) = appSpine(x);
      if (head is IrConst && head.ref.name == name) found = args;
    });
    return found!;
  }

  test('a value of a type not known yet, applied, is a function', () {
    // `Dflt(3)`: Dflt's `α` is unknown when `3` is applied; it is `?A →
    // ?B`, solved by the argument and the other side: `ℕ → ℕ`.
    final c = compileOne(
      'extern Dflt({α: Sort(u)}) → α = Dflt\n'
      '\n'
      'theorem t(f: ℕ → ℕ): Dflt(3) = f(3)\n',
    );
    expectClean(c);
    final nat = Prelude.nat.term;
    expect(implicitArgs(c, 'Dflt').first, IrPi(IrBinder('x', nat), nat));
    // In Lean, the call at its own arity is written with its implicit
    // argument, then applied: Lean elaborates no argument of a function
    // whose type it does not know yet.
    final env = c.environment;
    final lean = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, 'M'), sourcePath: 'M.prooflang').text;
    expect(lean, contains('(@Dflt (ℕ → ℕ)) 3 = f 3'));
  });

  test("an implicit argument's type is its solution's type", () {
    // `Trans(h, h2)`: `a = b` has no type argument, so `{α}` is fixed only
    // by `{a}`'s solution, `A: Sort(v)` (as `Eq.trans`'s, in Lean).
    final c = compileOne(
      'extern Trans({α: Sort(u)}, {a: α}, {b: α}, {c: α}, h: a = b, '
      'h2: b = c) → (a = c) = Eq.trans\n'
      '\n'
      'theorem t(A: Sort(v), B: Sort(v), C: Sort(v), h: A = B, h2: B = C): '
      'Trans(h, h2) = Trans(h, h2)\n',
    );
    expectClean(c);
    final args = implicitArgs(c, 'Trans');
    expect(args.first, const IrSort(LevelParam('v')));
    expect(args.any((a) => a is IrHole), isFalse);
  });
}
