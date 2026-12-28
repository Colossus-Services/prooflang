// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'dart:io';

import 'package:prooflang/src/cli/cli.dart';
import 'package:prooflang/src/ir/ir_canonical.dart';
import 'package:prooflang/src/ir/ir_decl.dart';
import 'package:prooflang/src/ir/ir_json.dart';
import 'package:prooflang/src/ir/ir_ops.dart';
import 'package:prooflang/src/ir/ir_printer.dart';
import 'package:prooflang/src/ir/ir_term.dart';
import 'package:prooflang/src/semantics/compilation.dart';
import 'package:test/test.dart';

const nat = IrConst(ConstRef.std('ℕ'));
const x = IrFVar(1, 'x');
const y = IrFVar(2, 'y');

IrTerm add(IrTerm a, IrTerm b) => IrBinary(IrBinaryOp.add, a, b);

void main() {
  group('substitution', () {
    test('abstract then instantiate is the identity', () {
      final t = add(x, IrNatLit(BigInt.one, nat));
      final body = abstractFVar(t, x.id);
      expect(body, add(const IrBVar(0, 'x'), IrNatLit(BigInt.one, nat)));
      expect(instantiate(body, x), t);
    });

    test('abstractFVars numbers the last variable 0', () {
      final t = abstractFVars(add(x, y), [x.id, y.id]);
      expect(t, add(const IrBVar(1, 'x'), const IrBVar(0, 'y')));
      expect(instantiateTelescope(t, [x, y]), add(x, y));
    });

    test('a telescope takes open values, each kept at its binder', () {
      // `x + y` at `x := BVar 0`, `y := BVar 3`: the 0 is no parameter. A
      // variable of a binder outside the telescope counts from there.
      const zero = IrBVar(0, 'a'), three = IrBVar(3, 'b');
      final t = add(const IrBVar(1, 'x'), const IrBVar(0, 'y'));
      expect(instantiateTelescope(t, [zero, three]), add(zero, three));
      expect(instantiateTelescope(const IrBVar(2, 'a'), [zero, three]), zero);
    });

    test('abstraction under a binder uses the binder depth', () {
      // ∀ z: x + z  —  abstracting x gives BVar 1 inside the ∀.
      final quant = IrQuant(
        IrQuantKind.forall,
        const IrBinder('z', nat),
        null,
        add(x, const IrBVar(0, 'z')),
      );
      final body = abstractFVar(quant, x.id) as IrQuant;
      expect(body.body, add(const IrBVar(1, 'x'), const IrBVar(0, 'z')));
    });

    test('β-reduction under a binder keeps outer variables bound', () {
      // ∀ a: (λ u ↦ u + a)(0)  →  ∀ a: 0 + a
      final lam = IrLam(
        const IrBinder('u', nat),
        add(const IrBVar(0, 'u'), const IrBVar(1, 'a')),
      );
      final term = IrQuant(
        IrQuantKind.forall,
        const IrBinder('a', nat),
        null,
        IrApp(lam, IrNatLit(BigInt.zero, nat)),
      );
      final reduced = betaReduce(term) as IrQuant;
      expect(
        reduced.body,
        add(IrNatLit(BigInt.zero, nat), const IrBVar(0, 'a')),
      );
    });

    test('terms holding lists compare element-wise (regression)', () {
      // Shallow list equality once made these unequal: separately built
      // lists were compared by identity.
      IrTerm set() => IrSetLit(nat, [IrNatLit(BigInt.one, nat), x]);
      expect(set(), set());
      expect(set().hashCode, set().hashCode);
      expect(IrTuple([x, y]), IrTuple([x, y]));
      expect(IrTuple([x, y]), isNot(IrTuple([y, x])));
    });

    test('equality ignores display names (α-equivalence)', () {
      final a = IrLam(const IrBinder('p', nat), const IrBVar(0, 'p'));
      final b = IrLam(const IrBinder('q', nat), const IrBVar(0, 'q'));
      expect(a, b);
      expect(a.hashCode, b.hashCode);
    });
  });

  group('what a term holds (0.149.0)', () {
    const f = IrConst(ConstRef('M', 'f'));
    // `match s with | p, q => f(p, q, i)`, `q`'s type mentioning `p` and [i]
    // counted from inside the arm.
    IrTerm matching(int i) => IrMatch(
      [x],
      [
        IrMatchArm(
          [
            const IrBinder('p', nat),
            const IrBinder('q', IrApp(f, IrBVar(0, 'p'))),
          ],
          [
            mkApps(f, const [IrBVar(1, 'p'), IrBVar(0, 'q')]),
          ],
          mkApps(f, [
            const IrBVar(1, 'p'),
            const IrBVar(0, 'q'),
            IrBVar(i, 'i'),
          ]),
        ),
      ],
      nat,
    );

    test('its loose variables, metavariables and free variables', () {
      expect(nat.looseBound, 0);
      expect(const IrBVar(2, 'a').looseBound, 3);
      // Bound by the λ, and one outside it.
      expect(const IrLam(IrBinder('a', nat), IrBVar(0, 'a')).looseBound, 0);
      expect(const IrLam(IrBinder('a', nat), IrBVar(2, 'b')).looseBound, 2);
      // A binder's type is outside the binder, a bound of `∈` too.
      expect(
        const IrLam(IrBinder('a', IrBVar(0, 'α')), IrBVar(0, 'a')).looseBound,
        1,
      );
      expect(matching(1).looseBound, 0);
      expect(matching(4).looseBound, 3);
      expect(matching(1).holdsFVar, isTrue);
      expect(matching(1).holdsMVar, isFalse);
      // The same of an application that keeps it and of a `const` one.
      const parts = [IrMVar(0), x, IrBVar(1, 'a')];
      for (final t in [
        mkApps(f, parts),
        const IrApp(IrApp(IrApp(f, IrMVar(0)), x), IrBVar(1, 'a')),
      ]) {
        expect(t.holdsMVar, isTrue);
        expect(t.holdsFVar, isTrue);
        expect(t.looseBound, 2);
      }
    });

    test('a term nothing is replaced in stays the same object', () {
      final closed = mkApps(f, [nat, IrNatLit(BigInt.one, nat)]);
      final body = add(closed, const IrBVar(0, 'a'));
      final result = instantiate(body, y) as IrBinary;
      expect(result.left, same(closed));
      expect(result.right, y);
      expect(transformTerm(matching(1), (_, _) => null), isA<IrMatch>());
      final set = IrSetLit(nat, [x]);
      expect(transformTerm(set, (_, _) => null), same(set));
      // One part replaced: built again, the others kept.
      final pair = IrTuple([closed, x]);
      final changed = abstractFVar(pair, x.id) as IrTuple;
      expect(changed, IrTuple([closed, const IrBVar(0, 'x')]));
      expect(changed.elements.first, same(closed));
    });
  });

  group('canonical form', () {
    test('context hoisting: hypotheses become implications', () {
      final closed = Canonical.closeTelescope(
        [
          const IrContextEntry(IrBinder('x', nat), ContextKind.variable),
          IrContextEntry(
            IrBinder(
              'h',
              IrBinary(
                IrBinaryOp.gt,
                const IrBVar(0, 'x'),
                IrNatLit(BigInt.zero, nat),
              ),
            ),
            ContextKind.hypothesis,
          ),
        ],
        IrBinary(
          IrBinaryOp.ge,
          const IrBVar(1, 'x'),
          IrNatLit(BigInt.zero, nat),
        ),
      );
      expect(const IrPrinter().term(closed), '∀ x: ℕ: x > 0 → x ≥ 0');
    });

    test('bounded ∀ unfolds to an implication, shifting the set', () {
      const s = IrFVar(9, 'S');
      final q = IrQuant(
        IrQuantKind.forall,
        const IrBinder('x', nat),
        s,
        IrBinary(IrBinaryOp.eq, const IrBVar(0, 'x'), const IrBVar(0, 'x')),
      );
      final c = Canonical.term(q) as IrQuant;
      expect(c.bound, isNull);
      expect(
        c.body,
        IrBinary(
          IrBinaryOp.implies,
          IrBinary(IrBinaryOp.mem, const IrBVar(0, 'x'), s),
          IrBinary(IrBinaryOp.eq, const IrBVar(0, 'x'), const IrBVar(0, 'x')),
        ),
      );
    });

    test('> and ≥ are flipped, ≠ and ∉ become negations', () {
      final c = Canonical.term(IrBinary(IrBinaryOp.gt, x, y));
      expect(c, IrBinary(IrBinaryOp.lt, y, x));
      expect(
        Canonical.term(IrBinary(IrBinaryOp.ne, x, y)),
        IrUnary(IrUnaryOp.not, IrBinary(IrBinaryOp.eq, x, y)),
      );
    });

    test('hashing an open term is refused', () {
      expect(
        () => SemanticHasher((r) => r.qualified).hashTerm(x),
        throwsStateError,
      );
    });

    test('η-equal terms hash alike (since 0.69.0)', () {
      final hasher = SemanticHasher((r) => r.qualified);
      const f = IrConst(ConstRef('M', 'f'));
      const g = IrConst(ConstRef('M', 'g'));
      // `λ i ↦ f(i)` is `f`; `λ i j ↦ f(i, j)` too, inner λ first.
      const once = IrLam(IrBinder('i', nat), IrApp(f, IrBVar(0, 'i')));
      const twice = IrLam(
        IrBinder('i', nat),
        IrLam(
          IrBinder('j', nat),
          IrApp(IrApp(f, IrBVar(1, 'i')), IrBVar(0, 'j')),
        ),
      );
      expect(hasher.hashTerm(once), hasher.hashTerm(f));
      expect(hasher.hashTerm(twice), hasher.hashTerm(f));
      // Not a λ whose function mentions its variable (`λ i ↦ g(i, i)`), nor
      // one applying another argument.
      const own = IrLam(
        IrBinder('i', nat),
        IrApp(IrApp(g, IrBVar(0, 'i')), IrBVar(0, 'i')),
      );
      expect(hasher.hashTerm(own), isNot(hasher.hashTerm(g)));
      const swapped = IrLam(
        IrBinder('i', nat),
        IrLam(
          IrBinder('j', nat),
          IrApp(IrApp(f, IrBVar(0, 'j')), IrBVar(1, 'i')),
        ),
      );
      expect(hasher.hashTerm(swapped), isNot(hasher.hashTerm(f)));
    });

    test('β-equal terms hash alike (since 0.148.0)', () {
      final hasher = SemanticHasher((r) => r.qualified);
      const f = IrConst(ConstRef('M', 'f'));
      const a = IrConst(ConstRef('M', 'a'));
      const b = IrConst(ConstRef('M', 'b'));
      // `(λ i j ↦ f(j, i))(a, b)` is `f(b, a)`: the family of a concrete
      // category's arrows at two objects.
      const family = IrLam(
        IrBinder('i', nat),
        IrLam(
          IrBinder('j', nat),
          IrApp(IrApp(f, IrBVar(0, 'j')), IrBVar(1, 'i')),
        ),
      );
      const applied = IrApp(IrApp(family, a), b);
      expect(
        hasher.hashTerm(applied),
        hasher.hashTerm(const IrApp(IrApp(f, b), a)),
      );
      expect(
        hasher.hashTerm(applied),
        isNot(hasher.hashTerm(const IrApp(IrApp(f, a), b))),
      );
      // Under a binder, and applied once only.
      expect(
        hasher.hashTerm(const IrLam(IrBinder('k', nat), IrApp(family, a))),
        hasher.hashTerm(
          const IrLam(
            IrBinder('k', nat),
            IrLam(IrBinder('j', nat), IrApp(IrApp(f, IrBVar(0, 'j')), a)),
          ),
        ),
      );
    });
  });

  group('JSON', () {
    test('every benchmark term round-trips through JSON', () {
      final files =
          Directory('example/benchmark')
              .listSync()
              .whereType<File>()
              .map((f) => f.path)
              .where((p) => p.endsWith('.prooflang'))
              .toList()
            ..sort();
      final (:root, :config) = findProject('example/benchmark');
      final c = Compilation.run(
        const FileSourceProvider(),
        root: root,
        config: config,
        entryPaths: files,
      );
      var count = 0;
      void roundTrip(IrTerm t) {
        count++;
        final back = IrJson.decodeTerm(IrJson.term(t));
        expect(back, t);
        // Display names survive too, so the decoded term prints the same.
        expect(const IrPrinter().term(back), const IrPrinter().term(t));
      }

      for (final m in c.elaboration.modules) {
        for (final o in m.obligations) {
          roundTrip(o.goal);
          for (final e in o.context) {
            roundTrip(e.binder.type);
          }
        }
        for (final d in m.decls) {
          if (d is IrDefinition) roundTrip(d.value);
        }
        expect(IrJson.module(m)['version'], IrJson.formatVersion);
      }
      expect(count, greaterThan(50));
    });

    test('unknown kinds are rejected', () {
      expect(() => IrJson.decodeTerm({'k': 'nope'}), throwsFormatException);
    });
  });
}
