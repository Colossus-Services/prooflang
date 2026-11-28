// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// `extern class`: a Lean typeclass outside the prelude, named so that a
/// binder of its type is an instance binder (what the importer emits for a
/// Mathlib class such as `Max`).
void main() {
  const source = '''
extern class MyMax(α: Type) → Type = Max from Init.Prelude
extern plain(α: Type) → Type = Max from Init.Prelude
theorem t(α: Type, i: MyMax(α), a: α): a = a
theorem u(α: Type, i: plain(α), a: α): a = a
''';

  IrTheorem theorem(String name) => moduleNamed(compileOne(source), 'M').decls
      .whereType<IrTheorem>()
      .firstWhere((t) => t.ref.name == name);

  test('a binder of an extern class is an instance binder', () {
    expectClean(compileOne(source));
    final kinds = theorem('t').context.map((e) => e.kind).toList();
    expect(kinds[1], ContextKind.instance);
  });

  test('a binder of a plain extern stays explicit', () {
    final kinds = theorem('u').context.map((e) => e.kind).toList();
    expect(kinds[1], isNot(ContextKind.instance));
  });

  test('the flag is in the IR and the printed source', () {
    final m = moduleNamed(compileOne(source), 'M');
    final externs = m.decls.whereType<IrExtern>().toList();
    expect(externs.map((e) => e.isClass), [true, false]);
    final parsed = parseString(source, uri: 'M.prooflang');
    expect(parsed.diagnostics, isEmpty);
    final printed = const AstPrinter().printModule(parsed.module);
    expect(printed, contains('extern class MyMax(α: Type) → Type = Max'));
    expect(printed, contains('extern plain(α: Type) → Type = Max'));
    // And it reads back to the same tree.
    expect(parseString(printed, uri: 'printed').module, parsed.module);
  });

  test('`class` is still usable as the start of a class declaration', () {
    // Only `extern class <name>` is the extern form; `class` alone keeps
    // declaring a ProofLang typeclass.
    expectClean(
      compileOne('''
class Pointed(α: Type):
    point: α
'''),
    );
  });
}
