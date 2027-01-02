// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/ir/ir_ops.dart';
import 'package:prooflang/src/ir/ir_term.dart';
import 'package:prooflang/src/types/definition_equations.dart';
import 'package:test/test.dart';

/// Terms read by equations (since 0.160.0). Lean checks the equations
/// themselves (`test/lean/definition_equations_test.dart`).
void main() {
  // Constants whose ProofLang name is their Lean name.
  IrConst constant(String lean) => IrConst(ConstRef('M', lean));
  IrTerm app(String lean, List<IrTerm> args) => mkApps(constant(lean), args);
  const hole = IrHole();
  const x = IrFVar(1, 'x'), f = IrFVar(2, 'f'), g = IrFVar(3, 'g');
  const functor = 'CategoryTheory.Functor';

  /// The reader of a module that has every constant but [missing].
  DefinitionEquations reading({Set<String> missing = const {}}) =>
      DefinitionEquations(
        leanNameOf: (ref) => ref.name,
        siblingNamed: (beside, lean) =>
            missing.contains(lean) ? null : ConstRef(beside.module, lean),
        whnf: (t) => t,
      );

  test('a function on a sum, at a side', () {
    IrTerm at(String side) => app('Sum.elim', [
      hole,
      hole,
      hole,
      f,
      g,
      app(side, [hole, hole, x]),
    ]);
    expect(reading().reduct(at('Sum.inl')), const IrApp(f, x));
    expect(reading().reduct(at('Sum.inr')), const IrApp(g, x));
    // Further arguments are the result's.
    expect(
      reading().reduct(IrApp(at('Sum.inl'), g)),
      const IrApp(IrApp(f, x), g),
    );
    // At a variable it is neither, nor short of an argument.
    expect(
      reading().reduct(app('Sum.elim', [hole, hole, hole, f, g, x])),
      isNull,
    );
    expect(reading().reduct(app('Sum.elim', [hole, hole, hole, f, g])), isNull);
  });

  test('an arrow by a composition needs what it does to objects', () {
    final ends = [for (var i = 10; i < 16; i++) IrFVar(i, 'c$i')];
    final composed = app('$functor.comp', [...ends, f, g]);
    final t = app('$functor.map', [
      hole,
      hole,
      hole,
      hole,
      composed,
      x,
      x,
      const IrFVar(4, 'h'),
    ]);
    final image = app('$functor.obj', [...ends.sublist(0, 4), f, x]);
    expect(
      reading().reduct(t),
      app('$functor.map', [
        ...ends.sublist(2, 6),
        g,
        image,
        image,
        app('$functor.map', [
          ...ends.sublist(0, 4),
          f,
          x,
          x,
          const IrFVar(4, 'h'),
        ]),
      ]),
    );
    // A module without `Functor.obj` has no way to write it.
    expect(reading(missing: {'$functor.obj'}).reduct(t), isNull);
  });

  test('a pattern looks into what the equations make of a term', () {
    // The constant functor at `x`, after an identity functor.
    IrTerm at(IrTerm by, IrTerm object) =>
        app('$functor.obj', [hole, hole, hole, hole, by, object]);
    final constant_ = app('$functor.const', [hole, hole, hole, hole]);
    final identity = app('$functor.id', [hole, hole]);
    expect(reading().reduct(at(at(constant_, x), f)), x);
    expect(reading().reduct(at(at(identity, at(constant_, x)), f)), x);
    expect(reading().reduct(at(at(identity, g), f)), isNull);
  });

  test('an instance may be left to search, a numeral may not', () {
    const formal = 'CategoryTheory.Limits.FormalCoproduct';
    final objects = app(formal, [x]);
    IrTerm arrow(IrTerm instance) =>
        app('Quiver.Hom', [objects, instance, f, g]);
    DefinitionEquations asking(bool Function(IrTerm, IrTerm, String) is_) =>
        DefinitionEquations(
          leanNameOf: (ref) => ref.name,
          siblingNamed: (beside, lean) => ConstRef(beside.module, lean),
          whnf: (t) => t,
          isInstance: is_,
        );
    final reader = asking((instance, type, name) {
      expect(type, objects);
      expect(name, '$formal.category');
      return instance is IrHole;
    });
    expect(reader.reduct(arrow(hole)), app('$formal.Hom', [x, hole, f, g]));
    expect(reader.reduct(arrow(x)), isNull);
    expect(reading().reduct(arrow(hole)), isNull, reason: 'none to ask');

    IrTerm degree(IrTerm n) => app('HomologicalComplex.X', [
      hole,
      hole,
      hole,
      hole,
      hole,
      app('$functor.obj', [
        hole,
        hole,
        hole,
        hole,
        app('ChainComplex.single₀', [hole, hole, hole, hole]),
        x,
      ]),
      n,
    ]);
    const nat = IrConst(ConstRef.std('Nat'));
    expect(reading().reduct(degree(IrNatLit(BigInt.zero, nat))), x);
    expect(reading().reduct(degree(IrNatLit(BigInt.one, nat))), isNull);
    expect(reading().reduct(degree(hole)), isNull);
  });

  test("the functor of Cat's identity, with no identity functor to write it "
      'by (0.162.0)', () {
    const ct = 'CategoryTheory';
    final cat = constant('$ct.Cat');
    IrTerm toFunctor(IrTerm arrow) =>
        app('$ct.Cat.Hom.toFunctor', [f, g, arrow]);
    final identity = toFunctor(app('$ct.CategoryStruct.id', [cat, hole, f]));
    final composed = toFunctor(
      app('$ct.CategoryStruct.comp', [
        cat,
        hole,
        f,
        const IrFVar(7, 'b'),
        g,
        const IrFVar(8, 'F'),
        const IrFVar(9, 'G'),
      ]),
    );
    IrTerm at(IrTerm by, IrTerm object) =>
        app('$functor.obj', [hole, hole, hole, hole, by, object]);
    DefinitionEquations asking({required bool cats}) => DefinitionEquations(
      leanNameOf: (ref) => ref.name,
      siblingNamed: (beside, lean) => switch (lean) {
        '$functor.id' || '$functor.comp' => null,
        _ => ConstRef(beside.module, lean),
      },
      whnf: (t) => t,
      isInstance: (instance, type, name) => cats && type == cat,
    );
    final reader = asking(cats: true);
    expect(reader.reduct(identity), isNull);
    expect(reader.reduct(at(identity, x)), x);
    expect(
      reader.reduct(
        app('$functor.map', [hole, hole, hole, hole, identity, x, x, g]),
      ),
      g,
    );
    expect(
      reader.reduct(at(composed, x)),
      at(
        app('$ct.Cat.Hom.toFunctor', [
          const IrFVar(7, 'b'),
          g,
          const IrFVar(9, 'G'),
        ]),
        at(
          app('$ct.Cat.Hom.toFunctor', [
            f,
            const IrFVar(7, 'b'),
            const IrFVar(8, 'F'),
          ]),
          x,
        ),
      ),
    );
    // Of another category's identity it says nothing.
    expect(asking(cats: false).reduct(at(identity, x)), isNull);
  });

  test('every equation is well formed, and no two begin alike', () {
    for (final source in definitionEquations) {
      expect(() => DefinitionEquation.parse(source), returnsNormally);
    }
    final lefts = [for (final e in definitionEquations) e.split('⇒').first];
    expect(lefts.toSet(), hasLength(lefts.length));
  });

  test('what is no equation is refused', () {
    for (final wrong in [
      '(a ?x)',
      '(a ?x) ⇒ ?y',
      '?x ⇒ ?x',
      '(a ?x ⇒ ?x',
      '(a ?x) b ⇒ ?x',
      '(_ ?x) ⇒ ?x',
      '(a ?x) ⇒ (b 0)',
      '(a [?x]) ⇒ ?x',
    ]) {
      expect(
        () => DefinitionEquation.parse(wrong),
        throwsFormatException,
        reason: wrong,
      );
    }
  });
}
