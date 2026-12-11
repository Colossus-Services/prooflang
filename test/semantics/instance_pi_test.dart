// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Π types over an instance, `[i: C] → β` (0.109.0): Lean's `[i : C] → β`,
/// whose instance a use leaves to search, as a declaration's instance
/// parameter. Before, `[` started no expression.
void main() {
  /// A theorem whose hypothesis `h` is polymorphic over an order, used at
  /// `α` (its `LE` given by `l`).
  const polymorphic = '''
theorem t(α: Type, l: LE(α), a: α, h: {β: Type} → [i: LE(β)] → (x: β) → x ≤ x, k: (p: a ≤ a) → ℕ): k(h(a)) = k(h(a))
''';

  /// The Lean generated for loose module `M` of [c].
  String leanOf(Compilation c, String module) {
    final env = c.environment;
    return LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    ).generate(moduleNamed(c, module), sourcePath: '$module.prooflang').text;
  }

  test('parses, and prints back as written', () {
    final parsed = parseString('module M\n$polymorphic', uri: 'M.prooflang');
    expect(parsed.diagnostics, isEmpty);
    final printed = const AstPrinter().printModule(parsed.module);
    expect(printed, contains('{β: Type} → [i: LE(β)] → (x: β) → x ≤ x'));
    // And reads back to the same tree.
    final again = parseString(printed, uri: 'M (printed).prooflang');
    expect(again.module, parsed.module);
  });

  test('is an instance binder, which a use leaves to search', () {
    final c = compileOne(polymorphic);
    expectClean(c);
    final t = declNamed(c, 'M', 't') as IrTheorem;
    final h = t.context.singleWhere((e) => e.binder.name == 'h');
    final outer = h.binder.type as IrPi;
    expect(outer.binder.info, BinderInfo.implicit);
    expect((outer.body as IrPi).binder.info, BinderInfo.instance);
  });

  test('the Lean generated states it with brackets', () {
    final lean = leanOf(compileOne(polymorphic), 'M');
    expect(lean, contains('[i : LE β] →'));
  });

  test('a use gives its instance by position, in @ form', () {
    // No implicit binder before it: the IR's hole for `[i]` must not be
    // read by Lean as `x` (`h _ a`, one argument too many).
    final c = compileOne('''
theorem t(α: Type, l: LE(α), a: α, h: [i: LE(α)] → (x: α) → x ≤ x, k: (p: a ≤ a) → ℕ): k(h(a)) = k(h(a))
''');
    expectClean(c);
    final lean = leanOf(c, 'M');
    expect(lean, contains('@h _ a'));
    expect(lean, isNot(contains('(h _ a)')));
  });

  test('a class-typed explicit binder stays explicit', () {
    final c = compileOne('''
theorem t(α: Type, a: α, h: (i: LE(α)) → a ≤ a): h = h
''');
    expectClean(c);
    final t = declNamed(c, 'M', 't') as IrTheorem;
    final h = t.context.singleWhere((e) => e.binder.name == 'h');
    expect((h.binder.type as IrPi).binder.info, BinderInfo.explicit);
  });

  test('only a class', () {
    expect(
      errorCodes(
        compileOne('theorem t(α: Type, a: α, h: [i: α] → a = a): h = h\n'),
      ),
      contains('PL3001'),
    );
  });

  test('needs its arrow', () {
    expect(
      errorCodes(compileOne('theorem t(α: Type, h: [i: LE(α)]): h = h\n')),
      contains('PL1106'),
    );
  });
}
