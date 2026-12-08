// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/prooflang.dart';
import 'package:test/test.dart';

import 'support.dart';

/// Implicit arguments given by name, `f{motive := m}` (since 0.82.0,
/// `doc/language_spec.md` §5.3): an eliminator's motive, which no
/// unification infers, stated; in Lean the eliminator with every argument
/// by position (`@Eq.ndrec α a m x b h`).
void main() {
  const ndrec =
      'extern EqNdrec({α: Sort(u2)}, {a: α}, {motive: α → Sort(u1)}, '
      'm: motive(a), {b: α}, h: a = b) → motive(b) = Eq.ndrec from '
      'Init.Prelude\n';

  /// The Lean generated for loose module `M` of [source], which must
  /// compile cleanly.
  String leanOf(String source) {
    final c = compileOne(source);
    expectClean(c);
    final env = c.environment;
    final codegen = LeanCodegen(
      typeOf: (r) => env[r]?.type,
      structureOf: env.structure,
      externOf: env.extern,
      planner: ProofPlanner(),
    );
    final m = moduleNamed(c, 'M');
    return codegen.generate(m, sourcePath: c.graph['M']!.parsed.file.uri).text;
  }

  const cast =
      '${ndrec}theorem t(α: Type, C: α → Type, a: α, b: α, h: a = b, '
      'x: C(a)): EqNdrec{motive := C}(x, h) = EqNdrec{motive := C}(x, h)\n';

  test('the motive fills its parameter; the rest are inferred', () {
    final c = compileOne(cast);
    expectClean(c);
    final statement = (declNamed(c, 'M', 't') as IrTheorem).statement;
    final (head, args) = appSpine((statement as IrBinary).left);
    expect((head as IrConst).ref.name, 'EqNdrec');
    // α, a, motive, x, b, h: the motive is the local `C`.
    expect(args, hasLength(6));
    expect(args[2], isA<IrBVar>());
    expect(args[3], isA<IrBVar>());
  });

  test('a λ motive is checked against the motive type', () {
    expectClean(
      compileOne(
        '${ndrec}theorem t(α: Type, a: α, b: α, h: a = b, x: a = a): '
        'EqNdrec{motive := λ y: α ↦ a = y}(x, h) = EqNdrec{motive := '
        'λ y: α ↦ a = y}(x, h)\n',
      ),
    );
    expect(
      errorCodes(
        compileOne(
          '${ndrec}theorem t(α: Type, a: α, b: α, h: a = b, x: a = a): '
          'EqNdrec{motive := a}(x, h) = EqNdrec{motive := a}(x, h)\n',
        ),
      ),
      isNotEmpty,
    );
  });

  test('Lean is given the eliminator with every argument', () {
    expect(leanOf(cast), contains('@Eq.ndrec α a C x b h'));
  });

  test('a name that is no implicit parameter, or given twice, is PL2017', () {
    expect(
      errorCodes(
        compileOne(
          '${ndrec}theorem t(α: Type, C: α → Type, a: α, b: α, h: a = b, '
          'x: C(a)): EqNdrec{mot := C}(x, h) = EqNdrec{mot := C}(x, h)\n',
        ),
      ),
      contains('PL2017'),
    );
    expect(
      errorCodes(
        compileOne(
          '${ndrec}theorem t(α: Type, C: α → Type, a: α, b: α, h: a = b, '
          'x: C(a)): EqNdrec{motive := C, motive := C}(x, h) = x\n',
        ),
      ),
      contains('PL2017'),
    );
  });

  test('an instance after a named argument is a parse error', () {
    final c = compileOne(
      '${ndrec}theorem t(α: Type, C: α → Type, a: α, b: α, h: a = b, '
      'x: C(a)): EqNdrec{motive := C, C}(x, h) = EqNdrec{motive := C}(x, h)\n',
    );
    expect(errorCodes(c), isNotEmpty);
  });

  test('the printer writes the named argument back', () {
    final first = parseString(
      'theorem t: f{i, motive := λ y: α ↦ y}(a) = a\n',
      uri: 'm.prooflang',
    );
    expect(first.diagnostics, isEmpty);
    final printed = const AstPrinter().printModule(first.module);
    // A λ in a list is parenthesized, as an argument is.
    expect(printed, contains('f{i, motive := (λ y: α ↦ y)}(a)'));
    expect(parseString(printed, uri: 'p.prooflang').module, first.module);
  });

  test('motiveParameter finds an eliminator\'s motive, by its name', () {
    final c = compileOne(ndrec);
    expectClean(c);
    final ext = declNamed(c, 'M', 'EqNdrec') as IrExtern;
    var type = ext.type;
    for (final p in ext.params.reversed) {
      type = IrPi(p.binder, type);
    }
    expect(motiveParameter(type), 2);
    // `Function.update`'s family `β` heads its result too, but is no motive.
    final update = compileOne(
      'extern FunctionUpdate({α: Sort(u)}, {β: α → Sort(v)}, '
      'f: (a: α) → β(a), a: α, v: β(a), a\': α) → β(a\') = Function.update '
      'from Mathlib.Logic.Function.Basic\n',
    );
    final u = declNamed(update, 'M', 'FunctionUpdate') as IrExtern;
    var uType = u.type;
    for (final p in u.params.reversed) {
      uType = IrPi(p.binder, uType);
    }
    expect(motiveParameter(uType), isNull);
  });
}
