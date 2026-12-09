// Copyright © 2026 Graciliano M. P. All rights reserved.
// This code is governed by the Apache License, Version 2.0.
// Please refer to the LICENSE and AUTHORS files for details.

@TestOn('vm')
library;

import 'package:prooflang/prooflang.dart';
import 'package:prooflang/src/cli/import_command.dart';
import 'package:prooflang/src/importer/lean_export.dart';
import 'package:prooflang/src/importer/lean_to_ir.dart';
import 'package:test/test.dart';

/// The importer's recursive unfoldings (since 0.88.0): a structurally
/// recursive definition (`Nat.iterate`), whose equation lemmas the exporter
/// sends as `match` arms, is imported as `extern … unfolds to match n: …`,
/// so a statement whose types agree only once `Nat.iterate f 0 x` unfolds
/// reads back (`Function.Iterate.rec_zero`).
void main() {
  // Hand-written exports, in the exporter's format.
  const one = {
    'k': 'succ',
    'l': {'k': 'zero'},
  };
  const u = {'k': 'param', 'n': 'u'};
  Map<String, Object?> c(String n, [List<Object> levels = const []]) => {
    'k': 'const',
    'n': n,
    'ls': levels,
  };
  Map<String, Object?> app(Object f, List<Object> args) {
    var e = f;
    for (final a in args) {
      e = {'k': 'app', 'f': e, 'a': a};
    }
    return e as Map<String, Object?>;
  }

  Map<String, Object?> bvar(int i) => {'k': 'bvar', 'i': i};
  Map<String, Object?> pi(
    String n,
    Object t,
    Object b, [
    String bi = 'default',
  ]) => {'k': 'pi', 'n': n, 'bi': bi, 't': t, 'b': b};
  Map<String, Object?> lam(
    String n,
    Object t,
    Object b, [
    String bi = 'default',
  ]) => {'k': 'lam', 'n': n, 'bi': bi, 't': t, 'b': b};
  const sortU = {'k': 'sort', 'l': u};
  const type0 = {'k': 'sort', 'l': one};
  final nat = c('Nat');
  Map<String, Object?> natLit(int n) => app(
    c('OfNat.ofNat', [
      const {'k': 'zero'},
    ]),
    [
      nat,
      {'k': 'nat', 'v': '$n'},
      app(c('instOfNatNat'), [
        {'k': 'nat', 'v': '$n'},
      ]),
    ],
  );
  Map<String, Object?> natAdd(Object a, Object b) => app(
    c('HAdd.hAdd', const [
      {'k': 'zero'},
      {'k': 'zero'},
      {'k': 'zero'},
    ]),
    [
      nat,
      nat,
      nat,
      app(
        c('instHAdd', const [
          {'k': 'zero'},
        ]),
        [nat, c('instAddNat')],
      ),
      a,
      b,
    ],
  );
  Map<String, Object?> iterate(Object level) => c('Nat.iterate', [level]);

  // `λ {α} op n x, body` over Nat.iterate's parameters: the last named
  // otherwise than the extern's `a`, as Lean's equations name it.
  Map<String, Object?> overParams(Object body) => lam(
    'α',
    sortU,
    lam(
      'op',
      pi('a', bvar(0), bvar(1)),
      lam('n', nat, lam('x', bvar(2), body)),
    ),
    'implicit',
  );

  Map<String, Object?> iterateDecl({
    bool withEquations = true,
    bool unboundVar = false,
    bool succPattern = false,
  }) => {
    'name': 'Nat.iterate',
    'kind': 'definition',
    'module': 'Mathlib.Logic.Function.Iterate',
    'levelParams': const ['u'],
    'type': pi(
      'α',
      sortU,
      pi(
        'op',
        pi('a', bvar(0), bvar(1)),
        pi('n', nat, pi('a', bvar(2), bvar(3))),
      ),
      'implicit',
    ),
    if (withEquations)
      'equations': {
        'discriminants': const [2],
        'arms': [
          // `Nat.iterate op 0 a = a`; with [unboundVar], an arm variable
          // its pattern does not bind (as a hypothesis binder would be).
          if (unboundVar)
            {
              'vars': 1,
              'patterns': [overParams(lam('h', nat, natLit(0)))],
              'body': overParams(lam('h', nat, bvar(1))),
            }
          else
            {
              'vars': 0,
              'patterns': [overParams(natLit(0))],
              'body': overParams(bvar(0)),
            },
          // `Nat.iterate op (a + 1) x = Nat.iterate op a (op x)`: its
          // variable named as the extern's parameter `a`, which it must
          // not capture.
          {
            'vars': 1,
            // With [succPattern], `Nat.succ a`: a constructor pattern,
            // which the checker would never reduce.
            'patterns': [
              overParams(
                lam(
                  'a',
                  nat,
                  succPattern
                      ? app(c('Nat.succ'), [bvar(0)])
                      : natAdd(bvar(0), natLit(1)),
                ),
              ),
            ],
            'body': overParams(
              lam(
                'a',
                nat,
                app(iterate(u), [
                  bvar(4),
                  bvar(3),
                  bvar(0),
                  app(bvar(3), [bvar(1)]),
                ]),
              ),
            ),
          },
        ],
      },
  };

  // `∀ (α : Type) (motive : α → Type) (f : α → α) (x : α) (arg : motive
  // x) (P : motive (f^[0] x) → Prop), P arg`: well typed in Lean, where
  // `f^[0] x` unfolds to `x`.
  final theorem = {
    'name': 'Foo.zero',
    'kind': 'theorem',
    'module': 'Foo',
    'levelParams': const <String>[],
    'type': pi(
      'α',
      type0,
      pi(
        'motive',
        pi('a', bvar(0), type0),
        pi(
          'f',
          pi('a', bvar(1), bvar(2)),
          pi(
            'x',
            bvar(2),
            pi(
              'arg',
              app(bvar(2), [bvar(0)]),
              pi(
                'P',
                pi(
                  'a',
                  app(bvar(3), [
                    app(iterate(one), [bvar(4), bvar(2), natLit(0), bvar(1)]),
                  ]),
                  const {
                    'k': 'sort',
                    'l': {'k': 'zero'},
                  },
                ),
                app(bvar(0), [bvar(1)]),
              ),
            ),
          ),
        ),
      ),
    ),
  };

  ImportedModule convert({
    bool withEquations = true,
    bool unboundVar = false,
    bool succPattern = false,
  }) => LeanToIr(
    LeanExport.fromJson({
      'version': 1,
      'module': 'Foo',
      'declarations': [theorem],
      'constants': [
        iterateDecl(
          withEquations: withEquations,
          unboundVar: unboundVar,
          succPattern: succPattern,
        ),
        // `Nat.succ`'s type, for [succPattern].
        {
          'name': 'Nat.succ',
          'kind': 'constructor',
          'module': 'Init.Prelude',
          'levelParams': const <String>[],
          'type': pi('n', nat, nat),
        },
      ],
    }),
    module: 'Imported',
  ).convert();

  test('a recursive definition is an extern unfolding to its equations', () {
    final m = convert();
    final e = m.externs.singleWhere((e) => e.leanName == 'Nat.iterate');
    expect(e.value, isA<IrMatch>());
    final outcome = importAndCheck(m);
    expect(
      outcome.source,
      contains(
        'unfolds to match n:\n'
        '    0 ↦ a\n'
        "    a' + 1 ↦ NatIterate(op, a', op(a))\n",
      ),
    );
    expect(outcome.mismatches, isEmpty, reason: outcome.source);
    expect(
      outcome.diagnostics.where((d) => d.isError),
      isEmpty,
      reason: outcome.source,
    );
  });

  test('without its equations it stays opaque, and the theorem fails', () {
    final m = convert(withEquations: false);
    final e = m.externs.singleWhere((e) => e.leanName == 'Nat.iterate');
    expect(e.value, isNull);
    final outcome = importAndCheck(m);
    expect(outcome.diagnostics.where((d) => d.isError), isNotEmpty);
  });

  test('an arm variable its patterns do not bind leaves it opaque', () {
    final m = convert(unboundVar: true);
    final e = m.externs.singleWhere((e) => e.leanName == 'Nat.iterate');
    expect(e.value, isNull);
  });

  test('a pattern the checker does not reduce leaves it opaque', () {
    final m = convert(succPattern: true);
    final e = m.externs.singleWhere((e) => e.leanName == 'Nat.iterate');
    expect(e.value, isNull);
  });

  test('the equations are read from the export', () {
    final d = LeanDecl.fromJson(iterateDecl());
    expect(d.equations!.discriminants, [2]);
    expect(d.equations!.arms.map((a) => a.vars), [0, 1]);
    expect(
      LeanDecl.fromJson(iterateDecl(withEquations: false)).equations,
      isNull,
    );
  });
}
