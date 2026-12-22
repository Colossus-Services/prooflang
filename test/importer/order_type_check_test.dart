// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

import 'package:prooflang/src/importer/order_type_check.dart';
import 'package:prooflang/src/ir/ir_canonical.dart';
import 'package:prooflang/src/ir/ir_ops.dart';
import 'package:prooflang/src/ir/ir_term.dart';
import 'package:prooflang/src/std/prelude.dart';
import 'package:test/test.dart';

void main() {
  IrConst c(String name) => IrConst(ConstRef('M', name));
  IrTerm app(String name, List<IrTerm> args) => mkApps(c(name), args);
  IrSort typeAt(String level) => IrSort(LevelSucc(LevelParam(level)));
  IrLam lam(IrTerm type, IrTerm body) => IrLam(IrBinder('x', type), body);
  IrPi pi(IrTerm type, IrTerm body) => IrPi(IrBinder('x', type), body);

  final alpha = c('α');

  // What the synonyms unfold to, as `λ params, value`.
  final unfoldings = <String, IrTerm>{
    // def Top (α) := Opt α, with an order of its own.
    'Top': lam(IrSort.type, app('Opt', const [IrBVar(0, 'x')])),
    // abbrev Elem (α) := Opt α
    'Elem': lam(IrSort.type, app('Opt', const [IrBVar(0, 'x')])),
    // abbrev Elem2 (α) := Elem α
    'Elem2': lam(IrSort.type, app('Elem', const [IrBVar(0, 'x')])),
    // abbrev NZ (a : α) := Sub (fun x => x ≠ a)
    'NZ': lam(
      alpha,
      app('Sub', [
        lam(
          alpha,
          const IrBinary(IrBinaryOp.ne, IrBVar(0, 'x'), IrBVar(1, 'y')),
        ),
      ]),
    ),
    // abbrev Syn.{u} := Box (Type u)
    'Syn': app('Box', [typeAt('u')]),
    // abbrev F : ℕ → Type, by recursion: `F (k + 1) := F k`.
    'F': lam(
      c('N'),
      IrMatch(
        const [IrBVar(0, 'x')],
        [
          IrMatchArm(
            [IrBinder('k', c('N'))],
            [
              app('succ', const [IrBVar(0, 'x')]),
            ],
            app('F', const [IrBVar(0, 'x')]),
          ),
        ],
        IrSort.type,
      ),
    ),
  };

  final check = OrderTypeCheck(
    hasher: SemanticHasher(
      (ref) => ref.isStd ? 'std:${ref.name}' : ref.qualified,
      // down (up a) is a, a structure of no parameters.
      projectionOf: (ref) => ref.name == 'down'
          ? (constructor: const ConstRef('M', 'up'), params: 0, field: 0)
          : null,
    ),
    // Not `Top`; `Opaque`'s unfolding is not stated.
    reducible: {
      for (final n in ['Elem', 'Elem2', 'NZ', 'Syn', 'F', 'Opaque'])
        ConstRef('M', n),
    },
    unfoldingOf: (ref) => unfoldings[ref.name],
  );

  /// Whether `a ≤ b` at [x] and at [y] differ, both ways round.
  bool differ(IrTerm x, IrTerm y) {
    IrTerm le(IrTerm at) => IrBinary(IrBinaryOp.le, c('a'), c('b'), at: at);
    final result = check.termsDiffer(le(x), le(y));
    expect(check.termsDiffer(le(y), le(x)), result);
    return result;
  }

  final opt = app('Opt', [alpha]);
  final top = app('Top', [alpha]);

  group('differ:', () {
    test('a synonym with an order of its own and what it unfolds to', () {
      expect(differ(top, opt), isTrue);
    });

    test('a synonym and the variable type it is over (`OrderDual(α)`)', () {
      final x = pi(IrSort.type, app('Dual', const [IrBVar(0, 'x')]));
      final y = pi(IrSort.type, const IrBVar(0, 'x'));
      expect(differ(x, y), isTrue);
    });

    test("in a function type's codomain or a product's component", () {
      expect(differ(pi(alpha, top), pi(alpha, opt)), isTrue);
      expect(
        differ(
          IrBinary(IrBinaryOp.prod, alpha, top),
          IrBinary(IrBinaryOp.prod, alpha, opt),
        ),
        isTrue,
      );
    });

    test('through a reducible synonym of one of them', () {
      expect(differ(app('Elem', [alpha]), top), isTrue);
    });

    test('in the second relation of two', () {
      IrTerm both(IrTerm at) => IrBinary(
        IrBinaryOp.and,
        IrBinary(IrBinaryOp.lt, c('a'), c('b'), at: alpha),
        IrBinary(IrBinaryOp.gt, c('a'), c('b'), at: at),
      );
      expect(check.termsDiffer(both(top), both(opt)), isTrue);
      expect(check.termsDiffer(both(top), both(top)), isFalse);
    });
  });

  group('do not differ (review of 0.125.0):', () {
    test('a reducible synonym and what it unfolds to, twice too', () {
      expect(differ(app('Elem', [alpha]), opt), isFalse);
      expect(differ(app('Elem2', [alpha]), opt), isFalse);
      expect(differ(pi(alpha, app('Elem2', [alpha])), pi(alpha, opt)), isFalse);
    });

    test("a function type's domain, which its order does not read", () {
      expect(differ(pi(top, alpha), pi(opt, alpha)), isFalse);
    });

    test("another constructor's argument (`⊆` at `Set(α)`)", () {
      expect(differ(app('Set', [top]), app('Set', [opt])), isFalse);
    });

    test('a projection at its constructor and its field; one stuck is not '
        'told', () {
      expect(
        differ(
          app('down', [
            app('up', [opt]),
          ]),
          opt,
        ),
        isFalse,
      );
      expect(differ(app('down', [c('p')]), opt), isFalse);
    });

    test("a number type re-read: the operands' largest, not the first's", () {
      IrTerm le(IrTerm at) => IrBinary(IrBinaryOp.le, c('a'), c('b'), at: at);
      final dual = app('Dual', [Prelude.nat.term]);
      expect(check.termsDiffer(le(dual), le(Prelude.nat.term)), isFalse);
    });

    test('a recursive reducible synonym: not unfolded without end', () {
      final f = app('F', [c('n')]);
      expect(differ(f, opt), isFalse);
      expect(differ(pi(alpha, f), pi(alpha, opt)), isFalse);
      expect(differ(f, f), isFalse);
    });

    test('a synonym whose value is not in canonical form (`≠`)', () {
      final sub = app('Sub', [
        lam(alpha, IrBinary(IrBinaryOp.ne, const IrBVar(0, 'x'), c('a'))),
      ]);
      expect(differ(app('NZ', [c('a')]), sub), isFalse);
    });

    test('a β-redex and its reduct', () {
      expect(differ(IrApp(lam(alpha, opt), c('a')), opt), isFalse);
    });

    test('two spellings of a term argument', () {
      expect(
        differ(
          app('Fin', [
            app('succ', [c('n')]),
          ]),
          app('Fin', [c('m')]),
        ),
        isFalse,
      );
    });

    test('two names of a universe', () {
      expect(differ(c('Syn'), app('Box', [typeAt('v')])), isFalse);
    });

    test('an instance argument stated on one side only', () {
      expect(
        differ(app('T', [alpha, c('A')]), app('T', [alpha, const IrHole()])),
        isFalse,
      );
    });

    test('a reducible synonym whose unfolding is not stated', () {
      expect(differ(app('Opaque', [alpha]), opt), isFalse);
    });

    test('a relation with no type recorded', () {
      final bare = IrBinary(IrBinaryOp.le, c('a'), c('b'));
      final at = IrBinary(IrBinaryOp.le, c('a'), c('b'), at: top);
      expect(check.termsDiffer(bare, at), isFalse);
    });
  });
}
